module

public import Obfuscation.Statements.lem_hybrid

@[expose] public section

namespace Obfuscation

open scoped BigOperators

theorem lem_hybrid : Statements.lem_hybrid := by
  intro n H t X eps h
  induction H with
  | zero =>
    intro D _
    have hlast : (Fin.last 0 : Fin (0 + 1)) = 0 := rfl
    simp [hlast, def_adv]
  | succ H ih =>
    have prefixBound := ih (fun j => X j.castSucc) (fun j => eps j.castSucc)
      (fun j => h j.castSucc)
    intro D hD
    have hprefix := prefixBound D hD
    have hlast := h (Fin.last H) D hD
    rw [Fin.sum_univ_castSucc]
    exact (Cslib.Crypto.Game.advantage_triangle _ (testGame D (X (Fin.last H).castSucc)) _).trans
      (add_le_add hprefix hlast)

end Obfuscation

end
