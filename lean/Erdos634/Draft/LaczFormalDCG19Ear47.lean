-- Draft/LaczFormalDCG19Ear47.lean -- STEP W1 (bridge to the winding layer WN): a SimpleLoop is a `WN.SimplePolyP`; vertices of P, P1, P2 (the pieces of a diagonal split) are injective.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear46
import Erdos634.Draft.LaczFormalIIcWN13

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem simplePolyP_of_loop {n : ℕ} [NeZero n] (Q : SimpleLoop n) : Erdos634.Draft.LaczFormal.WN.SimplePolyP Q.v := by
  intro i j hij z ⟨hz1, hz2⟩
  by_cases h1 : j = i + 1
  · have := Q.adj i
    have hz : z ∈ segment ℝ (Q.v i) (Q.v (i + 1)) ∩ segment ℝ (Q.v (i + 1)) (Q.v (i + 2)) := by
      rw [h1] at hz2
      have e : i + 1 + 1 = i + 2 := by rw [add_assoc, one_add_one_eq_two]
      rw [e] at hz2; exact ⟨hz1, hz2⟩
    rw [this] at hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [h1]; exact ⟨Or.inr rfl, Or.inl rfl⟩
  by_cases h2 : j + 1 = i
  · have := Q.adj j
    have hz : z ∈ segment ℝ (Q.v j) (Q.v (j + 1)) ∩ segment ℝ (Q.v (j + 1)) (Q.v (j + 2)) := by
      rw [← h2] at hz1
      have e : j + 1 + 1 = j + 2 := by rw [add_assoc, one_add_one_eq_two]
      rw [e] at hz1; exact ⟨hz2, hz1⟩
    rw [this] at hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [← h2]; exact ⟨Or.inl rfl, Or.inr rfl⟩
  exact absurd hz2 (Set.disjoint_left.mp (Q.nonadj i j (Ne.symm hij) h1 h2) hz1)

theorem inj_P {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) : Function.Injective P.v := fun a b h => inj_fin P hm a b h

end Erdos634.Draft.LaczFormal4E
