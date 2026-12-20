#!/usr/bin/env bash
# Kernel replay (leanchecker) of every module of the Obfuscation library, one module per process.
#
# Usage, from the repository root in a checkout with no local changes, after `lake build` in lean/:
#
#   ci/replay.sh [JOBS]
#
# JOBS is the number of modules replayed at once (default 6). A replay process needs about 2 GB;
# a few modules need more than 13 GB.
#
# Pass 1 replays every module, JOBS at a time. Pass 2 replays again, one at a time, every module
# that failed in pass 1, so that a module killed for lack of memory gets the whole machine. A
# module counts as replayed when `lake env leanchecker <module>` exits with status 0 in pass 1 or
# in pass 2.
#
# Output folder: $HOME/obfuscation-replay/<first 8 characters of the commit>/ (or REPLAY_OUT/<...>):
#   modules.txt          the modules, one per line
#   pass1.tsv, pass2.tsv module, exit status, seconds, peak memory in MB ("-" without GNU time)
#   logs/<module>.log    leanchecker's output for the module
#   failed.txt           the modules that replayed in neither pass
#   summary.txt          the verdict; its last line starts "REPLAY OK" or "REPLAY FAILED"
# The script exits with status 0 exactly when every module replayed.
set -u
export LC_ALL=C
cd "$(dirname "$0")/../lean" || exit 2

jobs="${1:-6}"
case "$jobs" in ''|*[!0-9]*|0) echo "JOBS must be a positive number" >&2; exit 2 ;; esac
commit=$(git rev-parse HEAD) || exit 2
tree=$(git rev-parse HEAD:./Obfuscation) || exit 2
out="${REPLAY_OUT:-$HOME/obfuscation-replay}/${commit:0:8}"
SECONDS=0

echo "commit:          $commit"
echo "Obfuscation tree: $tree"
if [ -n "$(git status --porcelain -- .)" ]; then
  echo "STOP: this checkout has local changes (git status --short); the replay needs a clean checkout." >&2
  exit 2
fi
checker=$(lake env sh -c 'command -v leanchecker' 2>/dev/null) || {
  echo "STOP: leanchecker was not found in this project's toolchain." >&2
  exit 2
}
echo "leanchecker:     $checker"
echo "checking that the build is complete (quick if lake build already ran)..."
built=$(lake build 2>&1 | tail -1)
echo "$built"
case "$built" in
  "Build completed successfully"*) ;;
  *) echo "STOP: lake build did not complete; run it and look at its errors." >&2; exit 2 ;;
esac

mkdir -p "$out/logs"
find Obfuscation -name '*.lean' | sed -e 's|\.lean$||' -e 's|/|.|g' | sort > "$out/modules.txt"
total=$(wc -l < "$out/modules.txt")

one() {  # one MODULE OUT: replay MODULE, print "module<TAB>status<TAB>seconds<TAB>peak MB"
  local m="$1" o="$2" s rc mem="-"
  s=$(date +%s)
  if [ -x /usr/bin/time ]; then
    /usr/bin/time -f '%M' -o "$o/logs/$m.mem" lake env leanchecker "$m" < /dev/null > "$o/logs/$m.log" 2>&1
    rc=$?
    mem=$(awk 'END { printf "%d", $1 / 1024 }' "$o/logs/$m.mem" 2>/dev/null)
    rm -f "$o/logs/$m.mem"
  else
    lake env leanchecker "$m" < /dev/null > "$o/logs/$m.log" 2>&1
    rc=$?
  fi
  printf '%s\t%s\t%s\t%s\n' "$m" "$rc" "$(( $(date +%s) - s ))" "${mem:--}"
}
export -f one

echo "pass 1: replaying $total modules, $jobs at a time; output in $out"
: > "$out/pass1.tsv"
( while sleep 60; do
    echo "$(date -u +%H:%M:%S) pass 1: $(wc -l < "$out/pass1.tsv") of $total done," \
         "$(awk -F'\t' '$2 != 0' "$out/pass1.tsv" | wc -l) failed so far"
  done ) &
progress=$!
xargs -P "$jobs" -I{} bash -c 'one "$1" "$2"' _ {} "$out" < "$out/modules.txt" >> "$out/pass1.tsv"
pkill -P "$progress" 2>/dev/null; kill "$progress" 2>/dev/null; wait "$progress" 2>/dev/null

awk -F'\t' '$2 != 0 { print $1 }' "$out/pass1.tsv" | sort > "$out/retry.txt"
retry=$(wc -l < "$out/retry.txt")
: > "$out/pass2.tsv"
if [ "$retry" -gt 0 ]; then
  echo "pass 2: replaying the $retry modules that failed in pass 1, one at a time"
  while read -r m; do
    one "$m" "$out" | tee -a "$out/pass2.tsv"
  done < "$out/retry.txt"
fi

awk -F'\t' '$2 == 0 { print $1 }' "$out/pass1.tsv" "$out/pass2.tsv" | sort -u > "$out/passed.txt"
comm -23 "$out/modules.txt" "$out/passed.txt" > "$out/failed.txt"
failed=$(wc -l < "$out/failed.txt")
peak=$(cat "$out/pass1.tsv" "$out/pass2.tsv" | awk -F'\t' '$4 != "-" && $4 + 0 > max { max = $4 + 0; m = $1 }
                                                        END { if (m != "") printf "%d MB (%s)", max, m; else print "not measured" }')
slow=$(cat "$out/pass1.tsv" "$out/pass2.tsv" | sort -t "$(printf '\t')" -k3,3n | tail -1 | awk -F'\t' '{ printf "%d s (%s)", $3, $1 }')
{
  echo "Kernel replay of the Obfuscation library"
  echo "date:            $(date -u '+%Y-%m-%d %H:%M UTC')"
  echo "commit:          $commit"
  echo "Obfuscation tree: $tree"
  echo "toolchain:       $(cat lean-toolchain)"
  echo "leanchecker:     $checker"
  echo "box:             $(nproc) cores, $(free -g | awk '/^Mem:/ { print $2 }') GB memory; $jobs at a time"
  echo "modules:         $total"
  echo "pass 1:          $(( total - retry )) replayed, $retry failed"
  echo "pass 2:          $(awk -F'\t' '$2 == 0' "$out/pass2.tsv" | wc -l) of $retry replayed"
  echo "peak memory:     $peak"
  echo "slowest module:  $slow"
  echo "wall time:       $(( SECONDS / 3600 )) h $(( SECONDS % 3600 / 60 )) min"
  if [ "$failed" -eq 0 ]; then
    echo "REPLAY OK: all $total modules replayed by the kernel"
  else
    echo "REPLAY FAILED: $failed of $total modules did not replay (failed.txt; logs/<module>.log):"
    sed 's/^/  /' "$out/failed.txt"
  fi
} | tee "$out/summary.txt"
[ "$failed" -eq 0 ]
