module

public import Obfuscation.Statements.lem_coinfix
public import Obfuscation.Proofs.lem_post

@[expose] public section

namespace Obfuscation

theorem lem_coinfix : Statements.lem_coinfix := by
  intro α n o t c eps Z X Y P h D hD
  unfold def_adv testGame processMixture
  rw [PMF.map_bind, PMF.map_bind]
  exact Cslib.Crypto.Game.advantage_bind_le_of_support Z _ _ fun z hz =>
    lem_post (P z) (h z hz).1 (h z hz).2 D hD

end Obfuscation

end
