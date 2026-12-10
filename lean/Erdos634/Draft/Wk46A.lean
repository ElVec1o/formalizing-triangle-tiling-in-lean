import Mathlib
import Erdos634.Draft.Wk42B

/-!
# Wk46A: the orientation sign of a similarity of the plane (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 20, p. 294: "we may assume that `P` has two vertices with rational coordinates"; Definition 18), Beeson-Zhang (corpus `sim_affine`).

A similarity `f` of the plane (`IsSim r f`, reflections allowed) multiplies every signed area `cross2 (x - z) (y - z)` by `s r^2` with the same `s = 1` or `s = -1` for all triples
(`simSign`).  This is what is needed to move a counter-clockwise convex polygon to a similar copy: the copy is counter-clockwise when `s = 1`, clockwise (reverse the vertex order) when `s = -1`.
Witnesses: the identity (`s = 1`) and the reflection `(x, y) -> (x, -y)` (`s = -1`), both satisfy `IsSim 1`; negative control: a map with `s` neither is not `IsSim` (the shear of `Wk42B`).
-/

open Erdos634.Geometry
open Erdos634.Laczkovich9z3 (IsSim)
open Erdos634.Draft.LaczFormal.Thm21 (cross2)

namespace Erdos634.Draft.Wk46A

/-- a linear isometry of the plane has determinant `1` or `-1` and multiplies `cross2` by it -/
theorem linIso_cross (L : Plane →ₗᵢ[ℝ] Plane) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ u w : Plane, cross2 (L u) (L w) = s * cross2 u w := by
  set e0 : Plane := EuclideanSpace.single 0 1 with he0
  set e1 : Plane := EuclideanSpace.single 1 1 with he1
  set a := (L e0) 0
  set c := (L e0) 1
  set b := (L e1) 0
  set d := (L e1) 1
  have hu : ∀ u : Plane, u = u 0 • e0 + u 1 • e1 := by
    intro u
    ext k
    fin_cases k <;> simp [he0, he1]
  have hLu : ∀ u : Plane, L u = u 0 • L e0 + u 1 • L e1 := by
    intro u
    conv_lhs => rw [hu u]
    rw [map_add, map_smul, map_smul]
  have hL0 : ∀ u : Plane, (L u) 0 = u 0 * a + u 1 * b := by
    intro u; rw [hLu u]; simp [a, b]
  have hL1 : ∀ u : Plane, (L u) 1 = u 0 * c + u 1 * d := by
    intro u; rw [hLu u]; simp [c, d]
  have hn0 : a ^ 2 + c ^ 2 = 1 := by
    have h := L.norm_map e0
    have h2 : ‖e0‖ = 1 := by simp [he0]
    rw [h2, EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    have := Real.sqrt_eq_one.mp h
    simpa [a, c] using this
  have hn1 : b ^ 2 + d ^ 2 = 1 := by
    have h := L.norm_map e1
    have h2 : ‖e1‖ = 1 := by simp [he1]
    rw [h2, EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    have := Real.sqrt_eq_one.mp h
    simpa [b, d] using this
  have hip : a * b + c * d = 0 := by
    have h := L.inner_map_map e0 e1
    have h2 : (inner ℝ e0 e1 : ℝ) = 0 := by simp [he0, he1, PiLp.inner_apply, Fin.sum_univ_two]
    rw [h2] at h
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h
    simp only [a, b, c, d]
    linarith
  have hdet : (a * d - b * c) ^ 2 = 1 := by
    have : (a * d - b * c) ^ 2 = (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) - (a * b + c * d) ^ 2 := by ring
    rw [this, hn0, hn1, hip]; norm_num
  refine ⟨a * d - b * c, ?_, fun u w => ?_⟩
  · have h3 : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by nlinarith [hdet]
    rcases mul_eq_zero.mp h3 with h | h
    · left; linarith
    · right; linarith
  · unfold cross2
    rw [hL0, hL0, hL1, hL1]
    ring

/-- **the sign of a similarity**: for `IsSim r f` there is `s = 1` or `s = -1` with `cross2 (f x - f z) (f y - f z) = s r^2 cross2 (x - z) (y - z)` -/
theorem simSign {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x y z : Plane, cross2 (f x - f z) (f y - f z) = s * r ^ 2 * cross2 (x - z) (y - z) := by
  obtain ⟨G, hG⟩ := Erdos634.Draft.LaczWrap3Rem23Set.sim_affine hf
  obtain ⟨s, hs, hc⟩ := linIso_cross G.linearIsometry
  refine ⟨s, hs, fun x y z => ?_⟩
  have h : ∀ p q : Plane, f p - f q = r • G.linearIsometry (p - q) := by
    intro p q
    rw [hG p, hG q, ← smul_sub]
    congr 1
    have := G.map_vsub p q
    simpa using this.symm
  rw [h x z, h y z]
  unfold cross2 at hc ⊢
  have := hc (x - z) (y - z)
  simp only [PiLp.smul_apply, smul_eq_mul]
  have e1 : ∀ u w : Plane, r * (G.linearIsometry u) 0 * (r * (G.linearIsometry w) 1) -
      r * (G.linearIsometry u) 1 * (r * (G.linearIsometry w) 0) =
      r ^ 2 * ((G.linearIsometry u) 0 * (G.linearIsometry w) 1 - (G.linearIsometry u) 1 * (G.linearIsometry w) 0) := by
    intro u w; ring
  rw [e1]
  rw [this]
  ring

/-! ### witnesses -/

theorem isSim_id : IsSim 1 (id : Plane → Plane) := ⟨one_pos, fun x y => by simp⟩

/-- the reflection `(x, y) -> (x, -y)` as a map of the plane -/
noncomputable def refl2 (p : Plane) : Plane := Erdos634.CertCoord.mkPt (p 0) (-(p 1))

theorem isSim_refl2 : IsSim 1 refl2 := by
  refine ⟨one_pos, fun x y => ?_⟩
  rw [one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, refl2, Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one, dist_neg_neg]

/-- witness `s = 1`: the identity with the positive triple `(0,0), (1,0), (0,1)` -/
theorem sign_id_witness : ∃ x y z : Plane, 0 < cross2 (x - z) (y - z) ∧
    cross2 ((id : Plane → Plane) x - id z) (id y - id z) = 1 * 1 ^ 2 * cross2 (x - z) (y - z) := by
  refine ⟨Erdos634.CertCoord.mkPt 1 0, Erdos634.CertCoord.mkPt 0 1, Erdos634.CertCoord.mkPt 0 0, ?_, by simp⟩
  simp [cross2, Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one]

/-- witness `s = -1`: the reflection reverses the sign of a positive triple, so the case `s = -1` of `simSign` occurs -/
theorem sign_refl_witness : ∃ x y z : Plane, 0 < cross2 (x - z) (y - z) ∧
    cross2 (refl2 x - refl2 z) (refl2 y - refl2 z) < 0 := by
  refine ⟨Erdos634.CertCoord.mkPt 1 0, Erdos634.CertCoord.mkPt 0 1, Erdos634.CertCoord.mkPt 0 0, ?_, ?_⟩
  · simp [cross2, Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one]
  · simp [cross2, refl2, Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one]

end Erdos634.Draft.Wk46A

#print axioms Erdos634.Draft.Wk46A.simSign
#print axioms Erdos634.Draft.Wk46A.sign_refl_witness
