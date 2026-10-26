-- Draft/LaczFormalDM140T51g.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1: the THIRD residue triple (4,10,10)/24 (isosceles tile).
--   Finding (2026-10-24): (4,10,10)/24 is not a survivor of the printed problem in the sense of the two printed survivors, because the k = 5
--   conjugate tile is (20,2,2)/24 (the only orientation with angle sum pi; the reflected (4,22,22) has sum 2 pi), whose admissible vertex vectors are
--   all on the hyperplane 2p - q - r = 0, so no weight kills anything.  What survives is only the corner count: the corner total C satisfies
--   4C0+10C1+10C2 = 24 and 20C0+2C1+2C2 = 24, i.e. C0 = 1, C1+C2 = 2, so every corner holds exactly one tile angle: the target is a permutation
--   of (4,10,10), case (i) (the tile itself, isosceles, tiles T).  Hence for a target that is not case (i) it is impossible; for case (i) it is
--   not a counterexample.  So the print omits it correctly (it is case (i)); the omission is an unstated one-line step, not a gap.
--   Conditional on `T51e.TriConjData` exactly as `survivor_A/B` (audit CH4 N4: this is the conditional form; `TriConjData` is discharged, unconditional in `T51h3.kill_4_10_10_unc`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1; Combinatorica 10 (1990)), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51e

open scoped BigOperators Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.T51e

namespace Erdos634.Draft.LaczFormal.T51g

variable {N : ℕ}

theorem cert1_C : ∀ c : Fin 3 → ℕ,
    (∑ i, (![4, 10, 10] : Fin 3 → ℕ) i * c i = 24 ∨ ∑ i, (![4, 10, 10] : Fin 3 → ℕ) i * c i = 2 * 24) →
    (∑ i, (![20, 2, 2] : Fin 3 → ℕ) i * c i = 24 ∨ ∑ i, (![20, 2, 2] : Fin 3 → ℕ) i * c i = 2 * 24) →
    0 ≤ ∑ i, (![0, 0, 0] : Fin 3 → ℤ) i * (c i : ℤ) := by
  intro c h1 h2
  simp only [Fin.sum_univ_three]
  simp

set_option maxHeartbeats 1600000 in
theorem corner_C (f : Fin 3 → Fin 3 → ℕ) (u u' : Fin 3 → ℕ) (hup : ∀ j, 0 < u j) (hus : ∑ j, u j = 24)
    (h1 : ∀ j, ∑ i, (![4, 10, 10] : Fin 3 → ℕ) i * f j i = u j) (h2 : ∀ j, ∑ i, (![20, 2, 2] : Fin 3 → ℕ) i * f j i = u' j)
    (hs' : ∑ j, u' j = 24) :
    (u 0 = 4 ∧ u 1 = 10 ∧ u 2 = 10) ∨ (u 0 = 10 ∧ u 1 = 4 ∧ u 2 = 10) ∨ (u 0 = 10 ∧ u 1 = 10 ∧ u 2 = 4) := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2
  have p0 := hup 0; have p1 := hup 1; have p2 := hup 2
  simp only [Fin.sum_univ_three] at a0 a1 a2 b0 b1 b2 hus hs'
  simp at a0 a1 a2 b0 b1 b2
  have n0 : 1 ≤ f 0 0 + f 0 1 + f 0 2 := by omega
  have n1 : 1 ≤ f 1 0 + f 1 1 + f 1 2 := by omega
  have n2 : 1 ≤ f 2 0 + f 2 1 + f 2 2 := by omega
  have hF : f 0 0 + f 1 0 + f 2 0 = 1 := by omega
  have hQ : f 0 1 + f 1 1 + f 2 1 + (f 0 2 + f 1 2 + f 2 2) = 2 := by omega
  have s0 : (f 0 0 = 1 ∧ f 0 1 = 0 ∧ f 0 2 = 0) ∨ (f 0 0 = 0 ∧ f 0 1 = 1 ∧ f 0 2 = 0) ∨ (f 0 0 = 0 ∧ f 0 1 = 0 ∧ f 0 2 = 1) := by omega
  have s1 : (f 1 0 = 1 ∧ f 1 1 = 0 ∧ f 1 2 = 0) ∨ (f 1 0 = 0 ∧ f 1 1 = 1 ∧ f 1 2 = 0) ∨ (f 1 0 = 0 ∧ f 1 1 = 0 ∧ f 1 2 = 1) := by omega
  have s2 : (f 2 0 = 1 ∧ f 2 1 = 0 ∧ f 2 2 = 0) ∨ (f 2 0 = 0 ∧ f 2 1 = 1 ∧ f 2 2 = 0) ∨ (f 2 0 = 0 ∧ f 2 1 = 0 ∧ f 2 2 = 1) := by omega
  rcases s0 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases s1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases s2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- **`kill_4_10_10` (conditional on conjugate vertex data).**  Model `(4,10,10)/24`, k=5 conjugate `(20,2,2)/24`: the target is a permutation of
the model (case (i)); no non-(i) target exists. -/
theorem kill_4_10_10 (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (σ σt : Equiv.Perm (Fin 3)) (u : Fin 3 → ℕ)
    (hm : ∀ i, D.model.angleAt (σ i) = (![4, 10, 10] : Fin 3 → ℕ) i * Real.pi / 24)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / 24) (hu : ∑ j, u j = 24)
    (hconj : TriConjData D T σ 24 ![20, 2, 2]) :
    (u 0 = 4 ∧ u 1 = 10 ∧ u 2 = 10) ∨ (u 0 = 10 ∧ u 1 = 4 ∧ u 2 = 10) ∨ (u 0 = 10 ∧ u 1 = 10 ∧ u 2 = 4) := by
  obtain ⟨f, u', h1, h2, hs', -⟩ := E_kill_conj D T hreg 24 (by norm_num) _ _ u ![0, 0, 0] σ σt hm ht hconj cert1_C
    (by simp [Fin.sum_univ_three])
  have hup : ∀ j, 0 < u j := fun j => by
    have := Erdos634.Geometry.Tri.angleAt_pos'' T (σt j)
    rw [ht j] at this
    have h0 : (0 : ℝ) < (u j : ℝ) := by
      by_contra hh
      have h00 : (u j : ℝ) ≤ 0 := not_lt.mp hh
      have := mul_nonpos_of_nonpos_of_nonneg h00 Real.pi_pos.le
      linarith
    exact_mod_cast h0
  exact corner_C f u u' hup hu h1 h2 hs'

end Erdos634.Draft.LaczFormal.T51g

#print axioms Erdos634.Draft.LaczFormal.T51g.kill_4_10_10
