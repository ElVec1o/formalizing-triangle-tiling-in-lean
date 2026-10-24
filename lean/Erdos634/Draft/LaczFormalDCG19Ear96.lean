-- Draft/LaczFormalDCG19Ear96.lean -- NON-VACUITY (part 1): helper lemmas `disj_of_sep` (separating line), `corner_inter` (two non-collinear consecutive segments meet only at the shared vertex),
--   and the concrete TRIANGLE (0,0),(1,0),(0,1) as a SimpleLoop with injective vertices; `thm4_triangle`: the numeric consequence of `thm4_simple_polygon_final` for k = 3.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear95

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)

namespace Erdos634.Draft.LaczFormal4E

theorem disj_of_sep (a b c d : Plane) (α β γ : ℝ) (h1 : α * a 0 + β * a 1 ≤ γ) (h2 : α * b 0 + β * b 1 ≤ γ)
    (h3 : γ < α * c 0 + β * c 1) (h4 : γ < α * d 0 + β * d 1) : Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, t, hs, ht, hst, rfl⟩ ⟨s', t', hs', ht', hst', hz⟩
  have e1 : α * (s • a + t • b) 0 + β * (s • a + t • b) 1 ≤ γ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hγ : γ = s * γ + t * γ := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]
  rw [← hz] at e1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e1
  have hγ' : γ = s' * γ + t' * γ := by rw [← add_mul, hst', one_mul]
  rcases eq_or_lt_of_le hs' with h0 | h0
  · have : t' = 1 := by linarith
    subst this; rw [← h0] at e1; nlinarith
  · nlinarith [mul_pos h0 (sub_pos.mpr h3), mul_nonneg ht' (sub_pos.mpr h4).le]

theorem corner_inter (a b c : Plane) (h : oriP a b c ≠ 0) : segment ℝ a b ∩ segment ℝ b c = {b} := by
  ext z
  constructor
  · rintro ⟨hz1, hz2⟩
    have h1 := oriP_seg_zero a b z hz1
    rw [segment_eq_image'] at hz2
    obtain ⟨t, _, rfl⟩ := hz2
    rw [oriP_seg, oriP_self_right] at h1
    have : t * oriP a b c = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · rw [h0]; simp
    · exact absurd h0 h
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-- The triangle (0,0), (1,0), (0,1) as a vertex map. -/
noncomputable def triV : Fin 3 → Plane := ![mkPt 0 0, mkPt 1 0, mkPt 0 1]

theorem triV_inj : Function.Injective triV := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; have h0 := congrArg (fun p : Plane => p 0) h; have h1 := congrArg (fun p : Plane => p 1) h; simp [triV, mkPt_zero, mkPt_one] at h0 h1)

noncomputable def triLoop : SimpleLoop 3 where
  v := triV
  three_le := le_rfl
  nonadj := by
    intro i j h1 h2 h3
    exfalso
    fin_cases i <;> fin_cases j <;> simp at h1 h2 h3
  adj := by
    intro i
    fin_cases i
    · have := corner_inter (triV 0) (triV 1) (triV 2) (by unfold oriP; simp [triV, mkPt_zero, mkPt_one])
      simpa [triV] using this
    · have := corner_inter (triV 1) (triV 2) (triV 0) (by unfold oriP; simp [triV, mkPt_zero, mkPt_one])
      simpa [triV] using this
    · have := corner_inter (triV 2) (triV 0) (triV 1) (by unfold oriP; simp [triV, mkPt_zero, mkPt_one])
      simpa [triV] using this

theorem thm4_triangle : (TriplesR (loopRegion triLoop)).Finite ∧ (TriplesR (loopRegion triLoop)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 3 ^ 6 :=
  thm4_simple_polygon_final (le_rfl) triLoop triV_inj

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.thm4_triangle
