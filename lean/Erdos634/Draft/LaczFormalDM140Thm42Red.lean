import Erdos634.Draft.LaczFormalDM140T51i14

/-!
# Laczkovich, Discrete Math. 140 (1995), Theorem 4.2: the reduction step (PARTIAL; `s(T) <= 6` is NOT proved here)

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thms 4.1, 4.2), Beeson-Zhang, Beeson-Rosu.
Formalization debt, not progress on the /goal outcomes.  Register row V22.

Printed Thm 4.2: if the angles of `T` are not all rational multiples of `pi` then `s(T) <= 6`.  The printed proof is NOT a 3-line corollary of Thm 4.1:
after applying 4.1 it runs a case analysis (isosceles `T`: the subcases of (v), (vi) that force rational angles are discarded, the surviving
`(alpha,alpha,pi-2alpha)`, `(beta,beta,3alpha)`, `(alpha,alpha+beta,alpha+beta)` etc. each "determine" `(alpha,beta,gamma)`, with the incompatibility of
two of them; non-isosceles `T`: the remaining subcases, the `pi/3` sub-case, the "no angle is pi/3" sub-case with linear-dependence arguments).
Proved here: the first reduction step, namely
* `model_not_commensurable`: if `T` has an angle that is not a rational multiple of `pi`, so does the model of any dissection of `T` into similar pieces
  (the angles of `T` are non-negative integer combinations of the model angles, `stile_identity`);
* `thm42_reduction`: every class `m` in `sSet T` is the shape of a non-commensurable model whose ordered angles satisfy Thm 4.1's `Out` against the
  angles of `T` (so Thm 4.1 applies; this is the hypothesis `hnot` of `thm41_sim` discharged from the hypothesis of Thm 4.2).
NOT proved: the counting `sT T <= 6` (see internal working notes).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 (T3 Out)
open Erdos634.Draft.LaczFormal.T51i14 (sSet sT)
open Erdos634.Laczkovich9 (shape shape_perm)

namespace Erdos634.Draft.LaczFormal.T42Red

variable {N : ℕ}

theorem model_not_commensurable (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hT : ¬ ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi) : ¬ ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi := by
  intro h
  obtain ⟨c, ρ, hid, -⟩ := stile_identity D T hreg
  apply hT
  intro k
  choose q hq using h
  refine ⟨∑ l, (c (ρ.symm k) l : ℚ) * q l, ?_⟩
  have := hid (ρ.symm k)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by rw [hq l]; ring)

theorem thm42_reduction (T : Tri) (hT : ¬ ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi) :
    ∀ m ∈ sSet T, ∃ (N : ℕ) (D : SimRD N), D.region = T.carrier ∧ shape D.model = m ∧
      (¬ ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi) ∧
      ∃ σ ρ : Equiv.Perm (Fin 3), Out (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
        (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) := by
  rintro m ⟨N, D, hreg, hm⟩
  have hnot := model_not_commensurable D T hreg hT
  exact ⟨N, D, hreg, hm, hnot, Erdos634.Draft.LaczFormal4.thm41_sim D T hreg hnot⟩

/-- Non-vacuity of the hypothesis: the equilateral-free example used elsewhere is rational, so the hypothesis of Thm 4.2 is the real content;
the logical shape `hT -> not commensurable model` is exhibited by the contrapositive on a rational triangle (arithmetic only). -/
theorem commensurable_closed (a b c : ℕ) (qa qb qc : ℚ) :
    ∃ q : ℚ, (a : ℝ) * (qa * Real.pi) + b * (qb * Real.pi) + c * (qc * Real.pi) = q * Real.pi :=
  ⟨a * qa + b * qb + c * qc, by push_cast; ring⟩

end Erdos634.Draft.LaczFormal.T42Red

#print axioms Erdos634.Draft.LaczFormal.T42Red.model_not_commensurable
#print axioms Erdos634.Draft.LaczFormal.T42Red.thm42_reduction
