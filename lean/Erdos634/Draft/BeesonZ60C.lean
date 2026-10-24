import Mathlib
import Erdos634.Draft.BeesonZ60B
import Erdos634.Congruence

/-!
# Beeson-Zhang bridge (3), part C: `tile_pair_zero` input for a tile of a real `CongruentDissection`

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 5.1), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Paliy, Zhang.
Formalization debt, not progress on the /goal outcomes.

`cPhi f X Y Z` is the `ccwPhi` of the triangle `X Y Z` taken in counterclockwise order (the order `X Y Z` if it is a left turn, else
`Y X Z`); it does not depend on the labelling of the three vertices (`cPhi_perm`).  `tile_phi_real`: for a tile of a
`CongruentDissection` whose model has vertices `x y z` with angles `(alpha, pi/3 - alpha, .)` and side lengths `|xy| = c`, `|yz| = a`,
`|zx| = b`, the tile's `cPhi` is `BeesonZ51.tilePhi` for one of the two orientations and some c-edge direction `psi`.
-/

namespace Erdos634.Draft.BeesonZ60

open Erdos634.Geometry Erdos634.Draft.BeesonZ51

noncomputable def cPhi (f : Real.Angle → ℝ) (X Y Z : Plane) : ℝ :=
  if 0 < crs (Y - X) (Z - Y) then ccwPhi f X Y Z else ccwPhi f Y X Z

theorem crs_cyc (X Y Z : Plane) : crs (Z - Y) (X - Z) = crs (Y - X) (Z - Y) := by
  simp only [crs, PiLp.sub_apply]; ring

theorem crs_swp (X Y Z : Plane) : crs (X - Y) (Z - X) = -crs (Y - X) (Z - Y) := by
  simp only [crs, PiLp.sub_apply]; ring

theorem ccwPhi_cyc (f : Real.Angle → ℝ) (X Y Z : Plane) : ccwPhi f X Y Z = ccwPhi f Y Z X := by
  unfold ccwPhi; ring

theorem cPhi_cyc (f : Real.Angle → ℝ) (X Y Z : Plane) :
    cPhi f X Y Z = cPhi f Y Z X := by
  unfold cPhi
  rw [crs_cyc X Y Z]
  split_ifs
  · exact ccwPhi_cyc f X Y Z
  · rw [ccwPhi_cyc f Y X Z, ccwPhi_cyc f X Z Y]

theorem cPhi_swp (f : Real.Angle → ℝ) (X Y Z : Plane) (hn : crs (Y - X) (Z - Y) ≠ 0) :
    cPhi f X Y Z = cPhi f Y X Z := by
  unfold cPhi
  rw [crs_swp X Y Z]
  rcases lt_or_gt_of_ne hn with h | h
  · rw [if_neg (not_lt.mpr h.le), if_pos (by linarith)]
  · rw [if_pos h, if_neg (not_lt.mpr (by linarith))]

theorem perm_cases : ∀ ρ : Equiv.Perm (Fin 3),
      (ρ 0 = 0 ∧ ρ 1 = 1 ∧ ρ 2 = 2) ∨ (ρ 0 = 1 ∧ ρ 1 = 2 ∧ ρ 2 = 0) ∨ (ρ 0 = 2 ∧ ρ 1 = 0 ∧ ρ 2 = 1) ∨
      (ρ 0 = 1 ∧ ρ 1 = 0 ∧ ρ 2 = 2) ∨ (ρ 0 = 0 ∧ ρ 1 = 2 ∧ ρ 2 = 1) ∨ (ρ 0 = 2 ∧ ρ 1 = 1 ∧ ρ 2 = 0) := by
  decide

theorem crs_perm_ne (v : Fin 3 → Plane) (hn : crs (v 1 - v 0) (v 2 - v 1) ≠ 0) (ρ : Equiv.Perm (Fin 3)) :
    crs (v (ρ 1) - v (ρ 0)) (v (ρ 2) - v (ρ 1)) ≠ 0 := by
  rcases perm_cases ρ with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;>
    (intro h; apply hn; simp only [crs, PiLp.sub_apply] at h ⊢; linarith)

/-- `cPhi` of a nondegenerate triple does not depend on the labelling of its vertices. -/
theorem cPhi_perm (f : Real.Angle → ℝ) (v : Fin 3 → Plane) (hn : crs (v 1 - v 0) (v 2 - v 1) ≠ 0)
    (ρ : Equiv.Perm (Fin 3)) : cPhi f (v (ρ 0)) (v (ρ 1)) (v (ρ 2)) = cPhi f (v 0) (v 1) (v 2) := by
  have n5 : crs (v 2 - v 0) (v 1 - v 2) ≠ 0 := by
    intro h; apply hn; simp only [crs, PiLp.sub_apply] at h ⊢; linarith
  have n6 : crs (v 1 - v 2) (v 0 - v 1) ≠ 0 := by
    intro h; apply hn; simp only [crs, PiLp.sub_apply] at h ⊢; linarith
  rcases perm_cases ρ with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c]
  · exact (cPhi_cyc f (v 0) (v 1) (v 2)).symm
  · rw [← cPhi_cyc f (v 1) (v 2) (v 0), ← cPhi_cyc f (v 0) (v 1) (v 2)]
  · exact (cPhi_swp f (v 0) (v 1) (v 2) hn).symm
  · rw [cPhi_swp f (v 0) (v 2) (v 1) n5, ← cPhi_cyc f (v 1) (v 2) (v 0), ← cPhi_cyc f (v 0) (v 1) (v 2)]
  · rw [cPhi_swp f (v 2) (v 1) (v 0) n6, ← cPhi_cyc f (v 0) (v 1) (v 2)]

theorem ne_of_crs {p0 p1 p2 : Plane} (hc : 0 < crs (p1 - p0) (p2 - p1)) :
    p1 - p0 ≠ 0 ∧ p2 - p1 ≠ 0 ∧ p0 - p2 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [PiLp.sub_apply, PiLp.zero_apply] at h0 h1
    simp only [crs, PiLp.sub_apply] at hc; rw [h0, h1] at hc; simp at hc
  · intro h; have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [PiLp.sub_apply, PiLp.zero_apply] at h0 h1
    simp only [crs, PiLp.sub_apply] at hc; rw [h0, h1] at hc; simp at hc
  · intro h; have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [PiLp.sub_apply, PiLp.zero_apply] at h0 h1
    simp only [crs, PiLp.sub_apply] at hc
    have e0 : p0 0 = p2 0 := by linarith
    have e1 : p0 1 = p2 1 := by linarith
    rw [e0, e1] at hc
    simp at hc
    nlinarith

theorem angle_iso (e : Plane ≃ᵢ Plane) (a b c : Plane) :
    EuclideanGeometry.angle (e a) (e b) (e c) = EuclideanGeometry.angle a b c := by
  have := (e.toRealAffineIsometryEquiv.toAffineIsometry).angle_map a b c
  simpa using this

/-- **Bridge (3), real tiles.** A tile of a `CongruentDissection` whose model carries the angles/sides of the `(a,b,c)` tile of Lemma 5.1
has `cPhi` equal to `BeesonZ51.tilePhi` for some orientation and c-edge direction. -/
theorem tile_phi_real {N : ℕ} (D : CongruentDissection N) (i : Fin N) (α : ℝ)
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (a b c : ℝ) (σ : Equiv.Perm (Fin 3))
    (hA0 : EuclideanGeometry.angle (D.model.pts (σ 1)) (D.model.pts (σ 0)) (D.model.pts (σ 2)) = α)
    (hA1 : EuclideanGeometry.angle (D.model.pts (σ 0)) (D.model.pts (σ 1)) (D.model.pts (σ 2)) = Real.pi / 3 - α)
    (hc : dist (D.model.pts (σ 0)) (D.model.pts (σ 1)) = c) (ha : dist (D.model.pts (σ 1)) (D.model.pts (σ 2)) = a)
    (hb : dist (D.model.pts (σ 2)) (D.model.pts (σ 0)) = b) :
    ∃ (o : Bool) (ψ : Real.Angle), cPhi (fAlpha α hα).val ((D.tile i).pts 0) ((D.tile i).pts 1) ((D.tile i).pts 2)
      = tilePhi α hα a b c o ψ := by
  obtain ⟨e, τ, hτ⟩ := D.tiles_congruent i
  set T := D.tile i with hT
  have hnd : crs (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 1) ≠ 0 := by
    have := T.det_ne_zero
    simp only [Tri.det, crs, PiLp.sub_apply] at this ⊢
    intro h; apply this; linarith
  set ρ : Equiv.Perm (Fin 3) := σ.trans τ.symm with hρ
  have hq : ∀ k, e (T.pts (ρ k)) = D.model.pts (σ k) := by
    intro k; rw [hτ (ρ k)]; simp [hρ]
  rw [← cPhi_perm _ T.pts hnd ρ]
  set X := T.pts (ρ 0) with hX; set Y := T.pts (ρ 1) with hY; set Z := T.pts (ρ 2) with hZ
  have a0 : EuclideanGeometry.angle Y X Z = α := by
    rw [← hA0, ← hq 0, ← hq 1, ← hq 2]; exact (angle_iso e _ _ _).symm
  have a1 : EuclideanGeometry.angle X Y Z = Real.pi / 3 - α := by
    rw [← hA1, ← hq 0, ← hq 1, ← hq 2]; exact (angle_iso e _ _ _).symm
  have dXY : ‖Y - X‖ = c := by rw [← hc, ← hq 0, ← hq 1, e.dist_eq, ← dist_eq_norm', dist_comm]
  have dYZ : ‖Z - Y‖ = a := by rw [← ha, ← hq 1, ← hq 2, e.dist_eq, ← dist_eq_norm', dist_comm]
  have dZX : ‖X - Z‖ = b := by rw [← hb, ← hq 0, ← hq 2, e.dist_eq, ← dist_eq_norm', dist_comm]
  have hn' : crs (Y - X) (Z - Y) ≠ 0 := crs_perm_ne T.pts hnd ρ
  unfold cPhi
  by_cases hpos : 0 < crs (Y - X) (Z - Y)
  · obtain ⟨n1, n2, n3⟩ := ne_of_crs hpos
    refine ⟨true, dirA (Y - X), ?_⟩
    rw [if_pos hpos]
    exact ccw_phi_true α hα a b c X Y Z n1 n2 n3 hpos a0 a1 dXY dYZ dZX
  · have hneg : 0 < crs (X - Y) (Z - X) := by
      rw [crs_swp X Y Z]
      rcases lt_or_gt_of_ne hn' with h | h
      · linarith
      · exact absurd h hpos
    obtain ⟨n1, n2, n3⟩ := ne_of_crs hneg
    refine ⟨false, dirA (X - Y), ?_⟩
    rw [if_neg hpos]
    rw [norm_sub_rev] at dXY
    rw [norm_sub_rev] at dZX
    rw [norm_sub_rev] at dYZ
    exact ccw_phi_false α hα a b c Y X Z n1 n2 n3 hneg a1 a0 dXY dZX dYZ

#print axioms tile_phi_real

end Erdos634.Draft.BeesonZ60
