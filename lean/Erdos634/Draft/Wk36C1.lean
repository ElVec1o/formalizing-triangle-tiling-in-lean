import Erdos634.Draft.Wk36B
import Erdos634.Draft.Wk36A

/-!
# Wk36C1: skew coordinates `x = V0 + p u + q w` and parallelogram membership (DCG 48 (2012), Theorem 2.1 (vi) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (vi) and its existence proof, pp. 335-336).

For `u, w` with `K = cross2 u w > 0` every point is `pq V0 u w p q = V0 + p u + q w` (`exists_pq`), `cross2` is bilinear in these coordinates
(`cross_pq`), and a parallelogram `pgramSet (pq a0 b0) (α1 u + α2 w) (β1 u + β2 w)` is described by two linear conditions
(`pgram_pq_lin`).  `sep_disj` is the half-plane separation of interiors for arbitrary sets.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.Wk36

/-- skew coordinates. -/
def pq (V0 u w : Plane) (p q : ℝ) : Plane := V0 + p • u + q • w

theorem cross_pq (u w : Plane) (α β γ δ : ℝ) :
    cross2 (α • u + β • w) (γ • u + δ • w) = (α * δ - β * γ) * cross2 u w := by
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem exists_pq {u w : Plane} (hK : 0 < cross2 u w) (V0 x : Plane) : ∃ p q : ℝ, x = pq V0 u w p q := by
  obtain ⟨K, hKd⟩ : ∃ K, K = cross2 u w := ⟨_, rfl⟩
  have hne : K ≠ 0 := by rw [hKd]; exact hK.ne'
  have e0 : K * (x 0 - V0 0) = cross2 (x - V0) w * u 0 + cross2 u (x - V0) * w 0 := by
    rw [hKd]; simp only [cross2, PiLp.sub_apply]; ring
  have e1 : K * (x 1 - V0 1) = cross2 (x - V0) w * u 1 + cross2 u (x - V0) * w 1 := by
    rw [hKd]; simp only [cross2, PiLp.sub_apply]; ring
  refine ⟨cross2 (x - V0) w / K, cross2 u (x - V0) / K, ?_⟩
  ext j; fin_cases j
  · show x 0 = V0 0 + cross2 (x - V0) w / K * u 0 + cross2 u (x - V0) / K * w 0
    field_simp
    linarith [e0]
  · show x 1 = V0 1 + cross2 (x - V0) w / K * u 1 + cross2 u (x - V0) / K * w 1
    field_simp
    linarith [e1]

theorem pq_sub (V0 u w : Plane) (p q p' q' : ℝ) :
    pq V0 u w p q - pq V0 u w p' q' = (p - p') • u + (q - q') • w := by
  unfold pq; module

theorem cond_pq {u w : Plane} (V0 X Y x : Plane) (a b a' b' p q : ℝ) (hX : X = pq V0 u w a b) (hY : Y = pq V0 u w a' b')
    (hx : x = pq V0 u w p q) :
    cross2 (Y - X) (x - X) = ((a' - a) * (q - b) - (b' - b) * (p - a)) * cross2 u w := by
  subst hX hY hx
  rw [pq_sub, pq_sub, cross_pq]

theorem mem_pgramSet_iff (O a b x : Plane) :
    x ∈ pgramSet O a b ↔ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, x - O = s • a + t • b := by
  constructor
  · rintro ⟨s, hs, t, ht, hx⟩
    exact ⟨s, hs, t, ht, by rw [hx]; abel⟩
  · rintro ⟨s, hs, t, ht, hx⟩
    exact ⟨s, hs, t, ht, by rw [add_assoc, ← hx]; abel⟩

theorem arith4 {cs ct Ls Lt ms mt : ℝ} (hcs : 0 < cs) (hct : 0 < ct) :
    (0 ≤ ct * Lt ∧ 0 ≤ cs * Ls ∧ 0 ≤ cs * ms - cs * Ls ∧ 0 ≤ ct * mt - ct * Lt) ↔
      ((0 ≤ Ls ∧ Ls ≤ ms) ∧ (0 ≤ Lt ∧ Lt ≤ mt)) := by
  have e1 : 0 ≤ cs * Ls ↔ 0 ≤ Ls := mul_nonneg_iff_of_pos_left hcs
  have e2 : 0 ≤ cs * ms - cs * Ls ↔ Ls ≤ ms := by
    rw [← mul_sub, mul_nonneg_iff_of_pos_left hcs, sub_nonneg]
  have e3 : 0 ≤ ct * Lt ↔ 0 ≤ Lt := mul_nonneg_iff_of_pos_left hct
  have e4 : 0 ≤ ct * mt - ct * Lt ↔ Lt ≤ mt := by
    rw [← mul_sub, mul_nonneg_iff_of_pos_left hct, sub_nonneg]
  rw [e1, e2, e3, e4]
  tauto

/-- **A parallelogram in skew coordinates.**  `Ns`, `Nt` are the two barycentric numerators; the data `cs, ct, Ls, Lt, ms, mt` only present them in the
form `cs * Ls`, `ct * Lt` with `δ = cs * ms = ct * mt`, so that the result is a pair of two-sided linear conditions. -/
theorem pgram_pq_lin {u w : Plane} {K : ℝ} (hK : cross2 u w = K) (hKp : 0 < K) (V0 : Plane)
    (a0 b0 α1 α2 β1 β2 p q cs ct Ls Lt ms mt : ℝ) (hcs : 0 < cs) (hct : 0 < ct) (hδ : 0 < α1 * β2 - α2 * β1)
    (hNs : (p - a0) * β2 - (q - b0) * β1 = cs * Ls) (hNt : α1 * (q - b0) - α2 * (p - a0) = ct * Lt)
    (hd1 : α1 * β2 - α2 * β1 = cs * ms) (hd2 : α1 * β2 - α2 * β1 = ct * mt) :
    pq V0 u w p q ∈ pgramSet (pq V0 u w a0 b0) (α1 • u + α2 • w) (β1 • u + β2 • w) ↔
      ((0 ≤ Ls ∧ Ls ≤ ms) ∧ (0 ≤ Lt ∧ Lt ≤ mt)) := by
  have hD : 0 < cross2 (α1 • u + α2 • w) (β1 • u + β2 • w) := by
    rw [cross_pq, hK]; exact mul_pos hδ hKp
  rw [mem_pgramSet_iff, ← pgram_halfplanes _ _ _ hD, ← arith4 hcs hct]
  have y1 : pq V0 u w p q - pq V0 u w a0 b0 = (p - a0) • u + (q - b0) • w := pq_sub _ _ _ _ _ _ _
  rw [y1]
  have c1 : cross2 (α1 • u + α2 • w) ((p - a0) • u + (q - b0) • w) = (α1 * (q - b0) - α2 * (p - a0)) * K := by
    rw [cross_pq, hK]
  have c2 : cross2 ((p - a0) • u + (q - b0) • w) (β1 • u + β2 • w) = ((p - a0) * β2 - (q - b0) * β1) * K := by
    rw [cross_pq, hK]
  have c3 : cross2 (β1 • u + β2 • w) ((p - a0) • u + (q - b0) • w - (α1 • u + α2 • w)) =
      (β1 * (q - b0 - α2) - β2 * (p - a0 - α1)) * K := by
    have : (p - a0) • u + (q - b0) • w - (α1 • u + α2 • w) = (p - a0 - α1) • u + (q - b0 - α2) • w := by module
    rw [this, cross_pq, hK]
  have c4 : cross2 (-(α1 • u + α2 • w)) ((p - a0) • u + (q - b0) • w - (α1 • u + α2 • w) - (β1 • u + β2 • w)) =
      ((-α1) * (q - b0 - α2 - β2) - (-α2) * (p - a0 - α1 - β1)) * K := by
    have h1 : -(α1 • u + α2 • w) = (-α1) • u + (-α2) • w := by module
    have h2 : (p - a0) • u + (q - b0) • w - (α1 • u + α2 • w) - (β1 • u + β2 • w) =
        (p - a0 - α1 - β1) • u + (q - b0 - α2 - β2) • w := by module
    rw [h1, h2, cross_pq, hK]
  rw [c1, c2, c3, c4]
  have n3 : β1 * (q - b0 - α2) - β2 * (p - a0 - α1) = cs * ms - cs * Ls := by
    rw [← hd1, ← hNs]; ring
  have n4 : (-α1) * (q - b0 - α2 - β2) - (-α2) * (p - a0 - α1 - β1) = ct * mt - ct * Lt := by
    rw [← hd2, ← hNt]; ring
  rw [n3, n4, hNs, hNt]
  have hcK : ∀ X : ℝ, 0 ≤ X * K ↔ 0 ≤ X := fun X => mul_nonneg_iff_of_pos_right hKp
  simp only [ge_iff_le, hcK]

/-- separating half-plane for arbitrary sets. -/
theorem interiors_disjoint_of_separating_set {S T : Set Plane} (f : Plane →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0)
    (c : ℝ) (h1 : ∀ x ∈ S, f x ≤ c) (h2 : ∀ x ∈ T, c ≤ f x) :
    Disjoint (interior S) (interior T) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hxt : x ∈ S := interior_subset hx1
  have hxu : x ∈ T := interior_subset hx2
  have hxc : f x = c := le_antisymm (h1 x hxt) (h2 x hxu)
  set g : Plane →ᵃ[ℝ] ℝ := AffineMap.const ℝ Plane c - f with hg
  have hglin : g.linear ≠ 0 := by
    intro hcon
    apply hf
    have : (AffineMap.const ℝ Plane c).linear - f.linear = 0 := hcon
    have hzero : (AffineMap.const ℝ Plane c).linear = 0 := rfl
    rw [hzero, zero_sub, neg_eq_zero] at this
    exact this
  have hgx : g x = 0 := by simp [hg, hxc]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx1)
  obtain ⟨y, hy, hyneg⟩ := Erdos634.Geometry.exists_neg_near_of_affine_zero g hglin hgx hr
  have hyt : y ∈ S := hball hy
  have : c < f y := by
    have hgy : g y = c - f y := rfl
    rw [hgy] at hyneg
    linarith
  exact absurd (h1 y hyt) (not_le.mpr this)

/-- the cross-product functional `x ↦ cross2 d (x - c)` is an affine functional, nonconstant for `d ≠ 0`. -/
theorem cross_sep {S T : Set Plane} (c d : Plane) (hd : d ≠ 0) (r : ℝ) (h1 : ∀ x ∈ S, cross2 d (x - c) ≤ r)
    (h2 : ∀ x ∈ T, r ≤ cross2 d (x - c)) : Disjoint (interior S) (interior T) := by
  have hne : c 0 ≠ c 0 + d 0 ∨ c 1 ≠ c 1 + d 1 := by
    by_contra hcon
    push Not at hcon
    apply hd
    ext j; fin_cases j
    · show d 0 = 0; linarith [hcon.1]
    · show d 1 = 0; linarith [hcon.2]
  refine interiors_disjoint_of_separating_set (lineFun (c 0) (c 1) (c 0 + d 0) (c 1 + d 1)) (lineFun_linear_ne_zero hne) r ?_ ?_
  · intro x hx
    have := h1 x hx
    rw [lineFun_apply]
    unfold cross2 at this
    simp only [PiLp.sub_apply] at this
    nlinarith [this]
  · intro x hx
    have := h2 x hx
    rw [lineFun_apply]
    unfold cross2 at this
    simp only [PiLp.sub_apply] at this
    nlinarith [this]

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.pgram_pq_lin
#print axioms Erdos634.Draft.Wk36.exists_pq
#print axioms Erdos634.Draft.Wk36.cross_sep
#print axioms Erdos634.Draft.Wk36.cond_pq
