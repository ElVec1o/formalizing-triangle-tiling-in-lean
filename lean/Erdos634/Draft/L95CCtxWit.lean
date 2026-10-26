import Erdos634.Draft.L95CFig3Br1
import Erdos634.Draft.L95CFig3gBr1
import Erdos634.Draft.L95CFig4Br2
import Erdos634.Draft.L95CFig5Br1
import Erdos634.Draft.L95CFig6Br1
import Erdos634.Draft.L95CFig7EBr1
import Erdos634.Draft.L95CFig7SBr1
import Erdos634.Draft.LaczFormalL35Print

/-!
# L95C CtxWit: every bridge context is inhabited (audit batch 2026-10-26, G2 / Ctx witnesses)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
Each `Ctx` of the bridge files has a concrete rational tile satisfying all its hypotheses, so no bridge theorem is vacuous:
* F3: k = 4/5, tile (25, 40, 39).   * F3g: k = 3/5, tile (25, 30, 11).   * F4: a0 = 1/2, tile (2, 3, 4).
* F5: a0 = 4/5, tile (20, 9, 25) (N > 0).   * F6, E7, S7: tile (5, 3, 7) (a^2 + ab + b^2 = c^2, b < a).
-/

namespace Erdos634.L95C

theorem ctx_F3_nonempty : Nonempty F3.Ctx := by
  obtain ⟨R, ra, rb, rc⟩ := Erdos634.LaczL35.exists_RTri_rat 25 40 39 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨R, 4/5, by norm_num, by norm_num, by rw [ra, rb]; norm_num, by rw [ra, rc]; norm_num,
    by norm_num⟩⟩

theorem ctx_F3g_nonempty : Nonempty F3g.Ctx := by
  obtain ⟨R, ra, rb, rc⟩ := Erdos634.LaczL35.exists_RTri_rat 25 30 11 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨R, 3/5, by norm_num, by norm_num, by rw [ra, rb]; norm_num, by rw [ra, rc]; norm_num,
    by norm_num⟩⟩

theorem ctx_F4_nonempty : Nonempty F4.Ctx := by
  obtain ⟨R, ra, rb, rc⟩ := Erdos634.LaczL35.exists_RTri_rat 2 3 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨R, 1/2, by norm_num, by norm_num, by rw [ra, rc]; norm_num, by rw [rb, rc]; norm_num⟩⟩

theorem ctx_F5_nonempty : Nonempty F5.Ctx := by
  obtain ⟨R, ra, rb, rc⟩ := Erdos634.LaczL35.exists_RTri_rat 20 9 25 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨R, 4/5, by norm_num, by norm_num, by rw [ra, rc]; norm_num, by rw [rb, rc]; norm_num,
    by norm_num⟩⟩

theorem ctx_F6_nonempty : Nonempty F6.Ctx := by
  obtain ⟨R, ra, rb, rc⟩ := Erdos634.LaczL35.exists_RTri_rat 5 3 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨R, by rw [ra, rb, rc]; norm_num⟩⟩

theorem ctx_E7_nonempty : Nonempty E7.Ctx := by
  obtain ⟨R, ra, rb, rc⟩ := Erdos634.LaczL35.exists_RTri_rat 5 3 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨R, by rw [ra, rb, rc]; norm_num, by rw [ra, rb]; norm_num⟩⟩

theorem ctx_S7_nonempty : Nonempty S7.Ctx := by
  obtain ⟨R, ra, rb, rc⟩ := Erdos634.LaczL35.exists_RTri_rat 5 3 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨R, by rw [ra, rb, rc]; norm_num, by rw [ra, rb]; norm_num⟩⟩

end Erdos634.L95C

#print axioms Erdos634.L95C.ctx_F5_nonempty
