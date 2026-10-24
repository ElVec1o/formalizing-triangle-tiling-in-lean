import Erdos634.Draft.LaczPathParityC9

/-!
# Path parity (K), chunk C10: the vertical order of two tiles is global (NOTE, UNAUDITED)

Credit: Michael Beeson (Lemma 12), Laczkovich (DCG 48 (2012)), Beeson-Zhang.  Formalization debt, not progress on /goal.
`xlo T, xhi T`: abscissa range of a tile.  `Below T U`: a line `alpha x + beta y = c`, `beta > 0`, separates `T` (under) from `U` (over).
`below_total`: two tiles with disjoint interiors are `Below` one way, or have abscissa ranges that only touch (Hahn-Banach).
`below_y_le`: `Below T U` forces every point of `T` under every point of `U` on a common vertical line.
-/

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

def xlo (T : Tri) : ℝ := min (min (T.pts 0 0) (T.pts 1 0)) (T.pts 2 0)
def xhi (T : Tri) : ℝ := max (max (T.pts 0 0) (T.pts 1 0)) (T.pts 2 0)

theorem carrier_x_mem (T : Tri) {P : Plane} (hP : P ∈ T.carrier) : xlo T ≤ P 0 ∧ P 0 ≤ xhi T := by
  have hconv : Convex ℝ {Q : Plane | xlo T ≤ Q 0 ∧ Q 0 ≤ xhi T} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor
    · have e : s * xlo T + t * xlo T = xlo T := by rw [← add_mul, hst, one_mul]
      nlinarith [mul_nonneg hs (sub_nonneg.2 ha.1), mul_nonneg ht (sub_nonneg.2 hb.1)]
    · have e : s * xhi T + t * xhi T = xhi T := by rw [← add_mul, hst, one_mul]
      nlinarith [mul_nonneg hs (sub_nonneg.2 ha.2), mul_nonneg ht (sub_nonneg.2 hb.2)]
  have hsub : Set.range T.pts ⊆ {Q : Plane | xlo T ≤ Q 0 ∧ Q 0 ≤ xhi T} := by
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [xlo, xhi, le_max_iff, min_le_iff]
  exact convexHull_min hsub hconv hP

/-- `T` lies under, `U` over, a line of positive `y`-coefficient. -/
def Below (T U : Tri) : Prop :=
  ∃ α β c : ℝ, 0 < β ∧ (∀ P ∈ T.carrier, α * P 0 + β * P 1 ≤ c) ∧ (∀ P ∈ U.carrier, c ≤ α * P 0 + β * P 1)

theorem below_y_le {T U : Tri} (h : Below T U) {P Q : Plane} (hP : P ∈ T.carrier) (hQ : Q ∈ U.carrier) (hx : P 0 = Q 0) :
    P 1 ≤ Q 1 := by
  obtain ⟨α, β, c, hβ, h1, h2⟩ := h
  have := h1 P hP; have := h2 Q hQ
  rw [hx] at *
  nlinarith

theorem clm_apply (f : Plane →L[ℝ] ℝ) (x : Plane) :
    f x = x 0 * f (EuclideanSpace.single 0 1) + x 1 * f (EuclideanSpace.single 1 1) := by
  have : x = x 0 • (EuclideanSpace.single 0 (1 : ℝ) : Plane) + x 1 • (EuclideanSpace.single 1 (1 : ℝ) : Plane) := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [this]
  simp [map_add, map_smul]

theorem below_total {T U : Tri} (h : Disjoint (interior T.carrier) (interior U.carrier)) :
    Below T U ∨ Below U T ∨ xhi T ≤ xlo U ∨ xhi U ≤ xlo T := by
  have hd : Disjoint (interior T.carrier) U.carrier := by
    rw [Set.disjoint_left]
    intro x hxT hxU
    have hcl : x ∈ closure (interior U.carrier) := by
      rw [U.convex.closure_interior_eq_closure_of_nonempty_interior U.interior_nonempty,
        U.isCompact.isClosed.closure_eq]
      exact hxU
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hcl _ isOpen_interior hxT
    exact Set.disjoint_left.1 h hy1 hy2
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open T.convex.interior isOpen_interior U.convex hd
  set α := f (EuclideanSpace.single 0 1) with hα
  set β := f (EuclideanSpace.single 1 1) with hβ
  have hT : ∀ P ∈ T.carrier, α * P 0 + β * P 1 ≤ u := by
    intro P hP
    have hcl : P ∈ closure (interior T.carrier) := by
      rw [T.convex.closure_interior_eq_closure_of_nonempty_interior T.interior_nonempty,
        T.isCompact.isClosed.closure_eq]
      exact hP
    have : f P ≤ u := by
      have hc : IsClosed {x : Plane | f x ≤ u} := isClosed_le f.continuous continuous_const
      exact closure_minimal (fun x hx => (hf1 x hx).le) hc hcl
    rw [clm_apply] at this; linarith
  have hU : ∀ P ∈ U.carrier, u ≤ α * P 0 + β * P 1 := by
    intro P hP; have := hf2 P hP; rw [clm_apply] at this; linarith
  rcases lt_trichotomy β 0 with hb | hb | hb
  · right; left
    exact ⟨-α, -β, -u, by linarith, fun P hP => by nlinarith [hU P hP], fun P hP => by nlinarith [hT P hP]⟩
  · rw [hb] at hT hU
    have vT : ∀ k, T.pts k ∈ T.carrier := fun k => subset_convexHull ℝ _ ⟨k, rfl⟩
    have vU : ∀ k, U.pts k ∈ U.carrier := fun k => subset_convexHull ℝ _ ⟨k, rfl⟩
    rcases lt_trichotomy α 0 with ha | ha | ha
    · right; right; right
      have h1 : ∀ k, u / α ≤ T.pts k 0 := fun k => by
        have := hT _ (vT k); rw [div_le_iff_of_neg ha]; nlinarith
      have h2 : ∀ k, U.pts k 0 ≤ u / α := fun k => by
        have := hU _ (vU k); rw [le_div_iff_of_neg ha]; nlinarith
      exact le_trans (max_le (max_le (h2 0) (h2 1)) (h2 2)) (le_min (le_min (h1 0) (h1 1)) (h1 2))
    · exfalso
      obtain ⟨a, ha'⟩ := T.interior_nonempty
      obtain ⟨b', hb'⟩ := U.interior_nonempty
      have e1 := hf1 a ha'
      have e2 := hf2 b' (interior_subset hb')
      rw [clm_apply] at e1 e2
      rw [← hα, ← hβ, ha, hb] at e1 e2
      linarith
    · right; right; left
      have h1 : ∀ k, T.pts k 0 ≤ u / α := fun k => by
        have := hT _ (vT k); rw [le_div_iff₀ ha]; nlinarith
      have h2 : ∀ k, u / α ≤ U.pts k 0 := fun k => by
        have := hU _ (vU k); rw [div_le_iff₀ ha]; nlinarith
      exact le_trans (max_le (max_le (h1 0) (h1 1)) (h1 2)) (le_min (le_min (h2 0) (h2 1)) (h2 2))
  · left; exact ⟨α, β, u, hb, hT, hU⟩

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.below_total
#print axioms Erdos634.Draft.LaczPathParityC.carrier_x_mem
