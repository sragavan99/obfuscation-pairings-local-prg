module

public import Obfuscation.Lib.CompilerProof.TableAssembly
public import Obfuscation.Lib.CompilerProof.SerializeCircuitTable
public import Obfuscation.Lib.CompilerProof.CutCircuits

public section

namespace Obfuscation.Compiler

open Cslib.Circuits

private def constTable (w : ℕ) {n o : ℕ} (C : def_circuit n o) :
    def_circuit w (countedTableWidth n C.size o) :=
  literal (encodeCountedCircuitTable n C.size o C.code)

private theorem eval_constTable {w n o : ℕ} (C : def_circuit n o) (x : def_bits w) :
    evalCircuit (constTable w C) x = encodeCountedCircuitTable n C.size o C.code := eval_literal _ _

private theorem gateCost_constTable (w : ℕ) {n o : ℕ} (C : def_circuit n o) :
    circuitGateCost (constTable w C) = countedTableWidth n C.size o := gateCost_literal _

private def appendPreparedTables {w n s t o p : ℕ}
    (left : def_circuit w (countedTableWidth n s o))
    (right : def_circuit w (countedTableWidth n t p)) :
    def_circuit w (countedTableWidth n (s + t) (o + p)) :=
  (appendCircuitTables n s t o p).comp (left.append right)

private def compPreparedTables {w n m p s t : ℕ}
    (inner : def_circuit w (countedTableWidth n s m))
    (outer : def_circuit w (countedTableWidth m t p)) :
    def_circuit w (countedTableWidth n (s + t) p) :=
  (compCircuitTables n m p s t).comp (inner.append outer)

private theorem eval_appendPreparedTables {w n s t o p : ℕ}
    (left : def_circuit w (countedTableWidth n s o))
    (right : def_circuit w (countedTableWidth n t p))
    (x : def_bits w) (C : def_circuit n o) (D : def_circuit n p)
    (hc : C.size ≤ s) (hd : D.size ≤ t)
    (hleft : evalCircuit left x = encodeCountedCircuitTable n s o C.code)
    (hright : evalCircuit right x = encodeCountedCircuitTable n t p D.code) :
    evalCircuit (appendPreparedTables left right) x =
      encodeCountedCircuitTable n (s + t) (o + p) (C.append D).code := by
  rw [appendPreparedTables, eval_comp, eval_append, hleft, hright]
  exact eval_appendCircuitTables C D (by rw [Circuit.length_code_fst]; exact hc) (by rw [Circuit.length_code_fst]; exact hd)

private theorem eval_compPreparedTables {w n m p s t : ℕ}
    (inner : def_circuit w (countedTableWidth n s m))
    (outer : def_circuit w (countedTableWidth m t p))
    (x : def_bits w) (C : def_circuit n m) (D : def_circuit m p)
    (hc : C.size ≤ s) (hd : D.size ≤ t)
    (hInner : evalCircuit inner x = encodeCountedCircuitTable n s m C.code)
    (hOuter : evalCircuit outer x = encodeCountedCircuitTable m t p D.code) :
    evalCircuit (compPreparedTables inner outer) x =
      encodeCountedCircuitTable n (s + t) p (D.comp C).code := by
  rw [compPreparedTables, eval_comp, eval_append, hInner, hOuter]
  exact eval_compCircuitTables C D (by rw [Circuit.length_code_fst]; exact hc) (by rw [Circuit.length_code_fst]; exact hd)

private theorem gateCost_appendPreparedTables {w n s t o p : ℕ}
    (left : def_circuit w (countedTableWidth n s o))
    (right : def_circuit w (countedTableWidth n t p)) :
    circuitGateCost (appendPreparedTables left right) =
      circuitGateCost left + circuitGateCost right + circuitGateCost (appendCircuitTables n s t o p) := by
  simp only [appendPreparedTables, circuitGateCost_comp, circuitGateCost_append]

private theorem gateCost_compPreparedTables {w n m p s t : ℕ}
    (inner : def_circuit w (countedTableWidth n s m))
    (outer : def_circuit w (countedTableWidth m t p)) :
    circuitGateCost (compPreparedTables inner outer) =
      circuitGateCost inner + circuitGateCost outer + circuitGateCost (compCircuitTables n m p s t) := by
  simp only [compPreparedTables, circuitGateCost_comp, circuitGateCost_append]

private abbrev selectTableCap {n : ℕ} (control : def_circuit n 1) (R s t : ℕ) : ℕ :=
  control.size + (t + s) + (Boolean.muxCircuit R).size

private def selectPreparedTables {w n R s t : ℕ} (control : def_circuit n 1)
    (left : def_circuit w (countedTableWidth n s R))
    (right : def_circuit w (countedTableWidth n t R)) :
    def_circuit w (countedTableWidth n (selectTableCap control R s t) R) :=
  compPreparedTables
    (appendPreparedTables (constTable w control)
      (appendPreparedTables right left))
    (constTable w (Boolean.muxCircuit R))

private theorem size_select_le {n R s t : ℕ} (control : def_circuit n 1)
    (left right : def_circuit n R) (hl : left.size ≤ s) (hr : right.size ≤ t) :
    (select control left right).size ≤ selectTableCap control R s t := by
  simp only [select, selectTableCap, Circuit.size_append, Circuit.size_comp]
  omega

private theorem eval_selectPreparedTables {w n R s t : ℕ} (control : def_circuit n 1)
    (left : def_circuit w (countedTableWidth n s R))
    (right : def_circuit w (countedTableWidth n t R))
    (x : def_bits w) (C D : def_circuit n R) (hc : C.size ≤ s) (hd : D.size ≤ t)
    (hl : evalCircuit left x = encodeCountedCircuitTable n s R C.code)
    (hr : evalCircuit right x = encodeCountedCircuitTable n t R D.code) :
    evalCircuit (selectPreparedTables control left right) x =
      encodeCountedCircuitTable n (selectTableCap control R s t) R (select control C D).code := by
  have h₁ := eval_appendPreparedTables right left x D C hd hc hr hl
  have fit₁ : (D.append C).size ≤ t + s := by rw [Circuit.size_append]; omega
  have h₂ := eval_appendPreparedTables
    (constTable w control) _ x control (D.append C) le_rfl fit₁ (eval_constTable control x) h₁
  have fit₂ : (control.append (D.append C)).size ≤ control.size + (t + s) := by
    rw [Circuit.size_append]
    omega
  exact eval_compPreparedTables
    _ (constTable w (Boolean.muxCircuit R)) x (control.append (D.append C)) (Boolean.muxCircuit R)
    fit₂ le_rfl h₂ (eval_constTable (Boolean.muxCircuit R) x)

private theorem gateCost_selectPreparedTables {w n R s t : ℕ} (control : def_circuit n 1)
    (left : def_circuit w (countedTableWidth n s R))
    (right : def_circuit w (countedTableWidth n t R)) :
    circuitGateCost (selectPreparedTables control left right) =
      countedTableWidth n control.size 1 +
      (circuitGateCost right + circuitGateCost left + circuitGateCost (appendCircuitTables n t s R R)) +
      circuitGateCost (appendCircuitTables n control.size (t + s) 1 (R + R)) +
      countedTableWidth (1 + (R + R)) (Boolean.muxCircuit R).size R +
      circuitGateCost (compCircuitTables n (1 + (R + R)) R (control.size + (t + s))
        (Boolean.muxCircuit R).size) := by
  unfold selectPreparedTables
  erw [gateCost_compPreparedTables, gateCost_appendPreparedTables, gateCost_appendPreparedTables]
  simp only [gateCost_constTable]

private def extendInput (i : ℕ) (b : Bool) : def_circuit i (i + 1) :=
  (Circuit.id Boolean.signature i).append (literal (fun _ : Fin 1 => b))

private theorem size_extendInput (i : ℕ) (b : Bool) : (extendInput i b).size = 1 := rfl

private def extendInputTable (i w : ℕ) (b : Bool) :
    def_circuit w (countedTableWidth i 1 (i + 1)) :=
  literal (encodeCountedCircuitTable i 1 (i + 1) (extendInput i b).code)

private theorem eval_extendInputTable (i w : ℕ) (b : Bool) (x : def_bits w) :
    evalCircuit (extendInputTable i w b) x =
      encodeCountedCircuitTable i 1 (i + 1) (extendInput i b).code :=
  eval_literal _ _

private theorem gateCost_extendInputTable (i w : ℕ) (b : Bool) :
    circuitGateCost (extendInputTable i w b) = countedTableWidth i 1 (i + 1) :=
  gateCost_literal _

private def extendTables (i R s : ℕ) :
    def_circuit (countedTableWidth (i + 1) s R) (countedTableWidth i ((1 + s) + (1 + s)) (R + R)) :=
  let w := countedTableWidth (i + 1) s R
  let getChild := Circuit.id Boolean.signature w
  let left := compPreparedTables (extendInputTable i w false) getChild
  let right := compPreparedTables (extendInputTable i w true) getChild
  appendPreparedTables left right

private theorem eval_extendTables {i R s : ℕ} (C : def_circuit (i + 1) R) (fit : C.size ≤ s) :
    evalCircuit (extendTables i R s)
      (encodeCountedCircuitTable (i + 1) s R C.code) =
      encodeCountedCircuitTable i ((1 + s) + (1 + s)) (R + R) (onExtensions C).code := by
  let w := countedTableWidth (i + 1) s R
  let x := encodeCountedCircuitTable (i + 1) s R C.code
  let readChild := Circuit.id Boolean.signature w
  have evalRead : evalCircuit readChild x = x := eval_id x
  have h (b : Bool) :=
    eval_compPreparedTables
      (extendInputTable i w b) readChild x (extendInput i b) C (size_extendInput i b).le fit
      (eval_extendInputTable i w b x) evalRead
  have f (b : Bool) : (C.comp (extendInput i b)).size ≤ 1 + s := by
    rw [Circuit.size_comp, size_extendInput]
    omega
  exact eval_appendPreparedTables _ _ x
    (C.comp (extendInput i false)) (C.comp (extendInput i true)) (f false) (f true) (h false) (h true)

private theorem gateCost_extendTables (i R s : ℕ) :
    circuitGateCost (extendTables i R s) =
      2 * (countedTableWidth i 1 (i + 1) + circuitGateCost (compCircuitTables i (i + 1) R 1 s)) +
        circuitGateCost (appendCircuitTables i (1 + s) (1 + s) R R) := by
  simp only [extendTables, gateCost_appendPreparedTables, gateCost_compPreparedTables,
    gateCost_extendInputTable, show ∀ n, circuitGateCost (Circuit.id Boolean.signature n) = 0 from fun _ => rfl]
  omega

/-- The cut's ciphertext circuit when both compiled encryptors have already been supplied. -/
@[expose] def puncturedCutFromEncryptors {i R : ℕ} (left right : def_circuit (i + 1) R)
    (hole : def_bits (i + 1)) (ct : def_bits R) : def_circuit i (R + R) :=
  onExtensions (select (addressEqCircuit hole)
    (select (addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val) left right) (literal ct))

private abbrev cutSelectorCap {i : ℕ} (R s t : ℕ) (hole : def_bits i) : ℕ :=
  selectTableCap (addressEqCircuit hole) R
    (selectTableCap (addressLtCircuit i (cutAddress i hole).val) R s t) R

/-- Gate capacity of the counted table, before reducing it to the requested public cap. -/
def puncturedCutTableCap {i : ℕ} (R s t : ℕ) (hole : def_bits i) : ℕ :=
  (1 + cutSelectorCap R s t hole) + (1 + cutSelectorCap R s t hole)

private theorem size_literal (n : ℕ) {R : ℕ} (ct : def_bits R) : (literal (n := n) ct).size = R := by
  simp [literal, constBitCircuit]

theorem size_puncturedCutFromEncryptors_le {i R s t : ℕ} (left right : def_circuit (i + 1) R)
    (hole : def_bits (i + 1)) (ct : def_bits R) (hl : left.size ≤ s) (hr : right.size ≤ t) :
    (puncturedCutFromEncryptors left right hole ct).size ≤ puncturedCutTableCap R s t hole := by
  have h₁ := size_select_le (addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val) left right hl hr
  have h₂ := size_select_le (addressEqCircuit hole) _ (literal ct) h₁ (size_literal _ ct).le
  change (select (addressEqCircuit hole) _ (literal ct)).size ≤ cutSelectorCap R s t hole at h₂
  change ((select _ _ _).comp (extendInput i false) |>.append
    ((select _ _ _).comp (extendInput i true))).size ≤ _
  simp only [Circuit.size_append, Circuit.size_comp, size_extendInput, puncturedCutTableCap]
  exact Nat.add_le_add (Nat.add_le_add_left h₂ _) (Nat.add_le_add_left h₂ _)

/-- Assemble the two supplied encryptors and the literal ciphertext into the punctured cut. -/
def puncturedCutTableCircuit {i : ℕ} (R s t : ℕ) (hole : def_bits (i + 1)) :
    def_circuit ((countedTableWidth (i + 1) s R + countedTableWidth (i + 1) t R) + R)
      (countedTableWidth i (puncturedCutTableCap R s t hole) (R + R)) :=
  let l := countedTableWidth (i + 1) s R
  let r := countedTableWidth (i + 1) t R
  let left := Circuit.wiring Boolean.signature (Fin.castAdd R ∘ Fin.castAdd r : Fin l → _)
  let right := Circuit.wiring Boolean.signature (Fin.castAdd R ∘ Fin.natAdd l : Fin r → _)
  let ct := (literalCircuitTable (i + 1) R).mapInputs (Fin.natAdd (l + r))
  let ordinary := selectPreparedTables
    (addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val) left right
  let punctured := selectPreparedTables
    (addressEqCircuit hole) ordinary ct
  (extendTables i R (cutSelectorCap R s t hole)).comp punctured

theorem eval_puncturedCutTableCircuit {i R s t : ℕ} (hole : def_bits (i + 1))
    (left right : def_circuit (i + 1) R) (ct : def_bits R) (hl : left.size ≤ s) (hr : right.size ≤ t) :
    evalCircuit (puncturedCutTableCircuit R s t hole)
      (bitsAppend (bitsAppend (encodeCountedCircuitTable (i + 1) s R left.code)
        (encodeCountedCircuitTable (i + 1) t R right.code)) ct) =
      encodeCountedCircuitTable i (puncturedCutTableCap R s t hole) (R + R)
        (puncturedCutFromEncryptors left right hole ct).code := by
  let l := countedTableWidth (i + 1) s R
  let r := countedTableWidth (i + 1) t R
  let leftWord := encodeCountedCircuitTable (i + 1) s R left.code
  let rightWord := encodeCountedCircuitTable (i + 1) t R right.code
  let x := bitsAppend (bitsAppend leftWord rightWord) ct
  let lRead := Circuit.wiring Boolean.signature (Fin.castAdd R ∘ Fin.castAdd r : Fin l → _)
  let rRead := Circuit.wiring Boolean.signature (Fin.castAdd R ∘ Fin.natAdd l : Fin r → _)
  let ctRead := (literalCircuitTable (i + 1) R).mapInputs (Fin.natAdd (l + r))
  have hLeft : evalCircuit lRead x = leftWord := by
    funext j
    change bitsAppend (bitsAppend leftWord rightWord) ct (Fin.castAdd R (Fin.castAdd r j)) = _
    rw [show bitsAppend (bitsAppend leftWord rightWord) ct (Fin.castAdd R (Fin.castAdd r j)) = _ from
      Fin.append_left _ _ _]
    exact Fin.append_left leftWord rightWord j
  have hRight : evalCircuit rRead x = rightWord := by
    funext j
    change bitsAppend (bitsAppend leftWord rightWord) ct (Fin.castAdd R (Fin.natAdd l j)) = _
    rw [show bitsAppend (bitsAppend leftWord rightWord) ct (Fin.castAdd R (Fin.natAdd l j)) = _ from
      Fin.append_left _ _ _]
    exact Fin.append_right leftWord rightWord j
  have hCt : evalCircuit ctRead x = encodeCountedCircuitTable (i + 1) R R (literal (n := i + 1) ct).code := by
    unfold ctRead
    rw [eval_mapInputs, show x ∘ Fin.natAdd (l + r) = ct from
      funext (Fin.append_right (bitsAppend leftWord rightWord) ct)]
    exact eval_literalCircuitTable _ _ _
  let lt := addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val
  let ordinary := selectPreparedTables lt lRead rRead
  have hOrdinary := eval_selectPreparedTables
    lt lRead rRead x left right hl hr hLeft hRight
  have hPuncture := eval_selectPreparedTables
    (addressEqCircuit hole) ordinary ctRead x
    (select lt left right) (literal ct) (size_select_le lt left right hl hr) (size_literal _ ct).le hOrdinary hCt
  have hFin : (select (addressEqCircuit hole) (select lt left right) (literal ct)).size ≤
      cutSelectorCap R s t hole := size_select_le _ _ _ (size_select_le lt left right hl hr) (size_literal _ ct).le
  change evalCircuit ((extendTables i R
    (cutSelectorCap R s t hole)).comp
      (selectPreparedTables (addressEqCircuit hole) ordinary ctRead)) x = _
  rw [eval_comp, hPuncture]
  exact eval_extendTables _ hFin

private theorem gateCount_le_gateCost {n o : ℕ} (C : def_circuit n o) :
    C.size ≤ circuitGateCost C := Nat.le_add_right _ _

private theorem gateCost_selectPreparedTables_le {w n R s t M : ℕ} (control : def_circuit n 1)
    (left : def_circuit w (countedTableWidth n s R)) (right : def_circuit w (countedTableWidth n t R))
    (hWidth : n + selectTableCap control R s t ≤ M)
    (hMuxWidth : 1 + (R + R) + (Boolean.muxCircuit R).size ≤ M) :
    circuitGateCost (selectPreparedTables control left right) ≤
      circuitGateCost left + circuitGateCost right + 1216 * M ^ 3 := by
  have hM : 1 ≤ M := by omega
  have hPow : M ^ 2 ≤ M ^ 3 :=
    Nat.pow_le_pow_right hM (by decide)
  dsimp only [selectTableCap] at hWidth
  have h1 := gateCost_appendCircuitTables_le_polynomial (n := n) (s := t) (t := s)
    (o := R) (p := R) hM (by omega) (by omega) (by omega)
  have h2 := gateCost_appendCircuitTables_le_polynomial (n := n) (s := control.size) (t := t + s)
    (o := 1) (p := R + R) hM (by omega) (by omega) (by omega)
  have h3 := gateCost_compCircuitTables_le_polynomial (n := n) (m := 1 + (R + R))
    (s := control.size + (t + s)) (t := (Boolean.muxCircuit R).size) (p := R)
    hM hWidth hMuxWidth (by omega)
  have h4 := countedTableWidth_le_polynomial (n := n) (s := control.size) (o := 1)
    hM (by omega) (by omega)
  have h5 := countedTableWidth_le_polynomial (n := 1 + (R + R)) (s := (Boolean.muxCircuit R).size)
    (o := R) hM hMuxWidth (by omega)
  rw [gateCost_selectPreparedTables]
  omega

private theorem gateCost_extendTables_le {i R s M : ℕ} (hM : 1 ≤ M)
    (width : i + ((1 + s) + (1 + s)) ≤ M) (outputs : R ≤ M) :
    circuitGateCost (extendTables i R s) ≤ 1216 * M ^ 3 := by
  have hPow : M ^ 2 ≤ M ^ 3 :=
    Nat.pow_le_pow_right hM (by decide)
  have h1 := countedTableWidth_le_polynomial (n := i) (s := 1) (o := i + 1)
    hM (by omega) (by omega)
  have h2 := gateCost_compCircuitTables_le_polynomial (n := i) (m := i + 1)
    (s := 1) (t := s) (p := R) hM (by omega) (by omega) outputs
  have h3 := gateCost_appendCircuitTables_le_polynomial (n := i) (s := 1 + s) (t := 1 + s)
    (o := R) (p := R) hM width outputs outputs
  rw [gateCost_extendTables]
  omega

/-- All intermediate table dimensions of the punctured cut fit a linear bound. -/
theorem puncturedCutTableCap_le {i : ℕ} (R s t : ℕ) (hole : def_bits (i + 1)) :
    i + puncturedCutTableCap R s t hole ≤ 256 * (i + 1 + R + s + t) := by
  have hLt := (gateCount_le_gateCost (addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val)).trans
    (gateCost_addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val)
  have hEq := (gateCount_le_gateCost (addressEqCircuit hole)).trans (gateCost_addressEqCircuit hole)
  have hMux := (gateCount_le_gateCost (Boolean.muxCircuit R)).trans (gateCost_muxCircuit_le R)
  simp only [puncturedCutTableCap, cutSelectorCap, selectTableCap]
  omega

theorem gateCost_puncturedCutTableCircuit_le {i R s t M : ℕ} (hole : def_bits (i + 1))
    (dims : 256 * (i + 1 + R + s + t) ≤ M) :
    circuitGateCost (puncturedCutTableCircuit R s t hole) ≤ 3663 * M ^ 3 := by
  let l := countedTableWidth (i + 1) s R
  let r := countedTableWidth (i + 1) t R
  let left := Circuit.wiring Boolean.signature (Fin.castAdd R ∘ Fin.castAdd r : Fin l → _)
  let right := Circuit.wiring Boolean.signature (Fin.castAdd R ∘ Fin.natAdd l : Fin r → _)
  let ct := (literalCircuitTable (i + 1) R).mapInputs (Fin.natAdd (l + r))
  let lt := addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val
  let eq := addressEqCircuit hole
  let ordinary := selectPreparedTables lt left right
  let cut := selectPreparedTables eq ordinary ct
  have hM : 1 ≤ M := by omega
  have hcap := (puncturedCutTableCap_le R s t hole).trans dims
  have hMux := (gateCount_le_gateCost (Boolean.muxCircuit R)).trans (gateCost_muxCircuit_le R)
  have hMuxWidth : 1 + (R + R) + (Boolean.muxCircuit R).size ≤ M := by omega
  have hEq : i + 1 + cutSelectorCap R s t hole ≤ M := by
    simp only [puncturedCutTableCap] at hcap
    omega
  have hLt : i + 1 + selectTableCap lt R s t ≤ M := by
    dsimp only [lt, cutSelectorCap, selectTableCap] at hEq ⊢
    omega
  have hOrd := gateCost_selectPreparedTables_le lt left right hLt hMuxWidth
  have hCut := gateCost_selectPreparedTables_le eq ordinary ct hEq hMuxWidth
  have hCt := gateCost_literalCircuitTable_le_polynomial (n := i + 1) (o := R) hM (by omega)
  have hExt := gateCost_extendTables_le (i := i) (R := R) (s := cutSelectorCap R s t hole)
    hM hcap (by omega)
  change circuitGateCost ((extendTables i R (cutSelectorCap R s t hole)).comp cut) ≤ _
  change circuitGateCost ordinary ≤ _ at hOrd
  change circuitGateCost cut ≤ _ at hCut
  simp only [left, right, ct, circuitGateCost_wiring, circuitGateCost_mapInputs] at hOrd hCut
  rw [circuitGateCost_comp]
  omega

/-- Serialize the selected cut when its actual size fits the recursive call's source cap. -/
theorem exists_puncturedCutCodeCircuit {i R s t S out M : ℕ} (hole : def_bits (i + 1))
    (hout : out = R + R) (dims : 256 * (i + 1 + R + s + t + S) ≤ M)
    (codeFits : codeWordBound S i out ≤ M) :
    ∃ C : def_circuit ((countedTableWidth (i + 1) s R + countedTableWidth (i + 1) t R) + R)
        (codeLength S i out),
      circuitGateCost C ≤ 6000 * M ^ 3 ∧
      ∀ (left right : def_circuit (i + 1) R) (ct : def_bits R)
        (_hl : left.size ≤ s) (_hr : right.size ≤ t),
        let child := puncturedCutFromEncryptors left right hole ct
        ∀ fit : circuitSize child ≤ S,
          let bounded : BoundedCircuit S i out :=
            ⟨child.comapOutputs (Fin.cast hout),
              (compiler_circuitSize_comapOutputs_cast _ _).trans_le fit⟩
          evalCircuit C
            (bitsAppend (bitsAppend (encodeCountedCircuitTable (i + 1) s R left.code)
              (encodeCountedCircuitTable (i + 1) t R right.code)) ct) = def_code bounded := by
  subst out
  let cap := puncturedCutTableCap R s t hole
  let cut := puncturedCutTableCircuit R s t hole
  let trim := resizeCircuitTable i cap (R + R) S
  let print := serializeCountedCircuitTable S i (R + R)
  refine ⟨print.comp (trim.comp cut), ?_, ?_⟩
  · have hM : 3 ≤ M := by omega
    have hcap := (puncturedCutTableCap_le R s t hole).trans (show 256 * (i + 1 + R + s + t) ≤ M by omega)
    have hCut := gateCost_puncturedCutTableCircuit_le hole
      (show 256 * (i + 1 + R + s + t) ≤ M by omega)
    have hTrim := gateCost_resizeCircuitTable_le_polynomial (n := i) (s := cap) (t := S)
      (o := R + R) (by omega : 1 ≤ M) hcap (by omega) (by omega)
    have hPrint := gateCost_serializeCountedCircuitTable_le_polynomial hM
      (show i + S ≤ M by omega) (by omega : R + R ≤ M) codeFits
    simp only [circuitGateCost_comp, cut, trim, print]
    omega
  · intro left right ct hl hr child fit bounded
    have hCut := eval_puncturedCutTableCircuit hole left right ct hl hr
    have hCount : child.code.1.length ≤ cap := by
      rw [Circuit.length_code_fst]
      exact size_puncturedCutFromEncryptors_le left right hole ct hl hr
    have hBounded : bounded.val = child := by
      change child.comapOutputs _ = child
      cases child
      rfl
    simp only [eval_comp, cut, trim, print, hCut]
    rw [eval_resizeCircuitTable _ hCount, ← hBounded, eval_serializeCountedCircuitTable bounded]

end Obfuscation.Compiler

end
