import Mathlib
import Erdos634.Draft.Wk40C
import Erdos634.Draft.LaczFormal9z

/-!
# Wk40E: DCG 48 (2012), Theorem 2.1 (iv), existence when the tile is the EQUILATERAL triangle, for every regular triangle `P`

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (iv)); the 9-tile regular tiling `Laczkovich9z.triC` (this project) is transported to `P` by a similarity.

For the equilateral tile (`alpha = beta = gamma = pi/3`, all sines equal, hence commensurable) the angle-sum argument of `Wk40B` cannot work (`alpha` IS a rational multiple of `pi`), and
regularity is a genuine labelling problem: the regular triangle cut into `p^2` unit triangles has a regular labelling iff `p >= 3` (exhaustive search `equi_lab.rs`: `p = 1, 2` none,
`p = 3, ..., 7` yes).  `Laczkovich9z.tri_regular` is the labelling for `p = 3` and one fixed triangle; here it is moved to an arbitrary regular triangle (`cntR_map`, `transport_explicit`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG
  Erdos634.Laczkovich9z Erdos634.Laczkovich9y Erdos634.CertCoord EuclideanGeometry Erdos634.LaczL35

namespace Erdos634.Draft.Wk40

theorem thm21_exist_iv_equi (P : ConvPoly 3) (hside : ∀ i, P.side i = P.side 0)
    (α β γ : ℝ) (hα : α = Real.pi / 3) (hβ : β = Real.pi / 3) (hsum : α + β + γ = Real.pi) :
    ∃ (N : ℕ) (T : PolyTiling N 3), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ := by
  have hγ : γ = Real.pi / 3 := by rw [hα, hβ] at hsum; linarith
  obtain ⟨T', hcar, hang, -⟩ := poly3_tri P hside
  have hh := iT_pos
  have hpos0 : 0 < cross2 (Phi 3 0 - Phi 0 0) (Phi 0 3 - Phi 0 0) := by
    simp only [cross2, PiLp.sub_apply, Phi_0, Phi_1]
    nlinarith [hh]
  set T0 := triOf (Phi 0 0) (Phi 3 0) (Phi 0 3) hpos0 with hT0
  have hT0car : triC.region = T0.carrier := by
    have e : triPoly.carrier = (convPoly3 (Phi 0 0) (Phi 3 0) (Phi 0 3) hpos0).carrier := rfl
    exact e.trans (convPoly3_carrier _ _ _ hpos0)
  let D0 : CongruentDissection 9 := triC.toCongruentDissection T0 hT0car
  have hT0ang : ∀ k, D0.target.angleAt k = Real.pi / 3 := by
    intro k
    have e : triPoly.angle k = (convPoly3 (Phi 0 0) (Phi 3 0) (Phi 0 3) hpos0).angle k := rfl
    have := Erdos634.Laczkovich9z4.equilateral_angle triPoly (fun i => by rw [tri_side, tri_side]) k
    rw [e, convPoly3_angle] at this
    exact this
  have e1 : ∠ (D0.target.pts 0) (D0.target.pts 1) (D0.target.pts 2) = ∠ (T'.pts 0) (T'.pts 1) (T'.pts 2) := by
    rw [ang1, ang1]; exact (hT0ang 1).trans (hang 1).symm
  have e2 : ∠ (D0.target.pts 1) (D0.target.pts 2) (D0.target.pts 0) = ∠ (T'.pts 1) (T'.pts 2) (T'.pts 0) := by
    rw [ang2, ang2]; exact (hT0ang 2).trans (hang 2).symm
  obtain ⟨r, hr, φ, D', hcar', hmod, htile⟩ := transport_explicit D0 T' e1 e2
  have hmodang : ∀ v, angleAt D'.model v = Real.pi / 3 := by
    intro v
    obtain ⟨τ, hτ⟩ := angle_perm_of_congruent hmod
    rw [← hτ v, scale_ang D0.model r hr]
    exact model_angle (τ v)
  have htileang : ∀ i v, angleAt (D'.tile i) v = Real.pi / 3 := by
    intro i v
    obtain ⟨τ, hτ⟩ := angle_perm_of_congruent (D'.tiles_congruent i)
    rw [← hτ v]
    exact hmodang _
  obtain ⟨idx, -, hcnt⟩ := tri_regular
  have hreg : RegularPQ D'.toRegion := by
    refine ⟨idx, fun i v => ?_, fun X => ?_⟩
    · show angleAt D'.model (idx i v) = angleAt (D'.tile i) v
      rw [hmodang, htileang]
    · have hφ : ∀ i k, (D'.toRegion.tile i).pts k = φ ((triC.tile i).pts k) := htile
      have hX : X = φ (φ.symm X) := (φ.apply_symm_apply X).symm
      rw [hX, cntR_map triC D'.toRegion idx φ hφ, cntR_map triC D'.toRegion idx φ hφ]
      exact hcnt _
  have hregion : D'.toRegion.region = P.carrier := hcar'.trans hcar
  refine ⟨9, ⟨D'.toRegion, P, hregion⟩, rfl, hreg, ?_, ?_, ?_⟩
  · show angleAt D'.model 0 = α
    rw [hmodang, hα]
  · show angleAt D'.model 1 = β
    rw [hmodang, hβ]
  · show angleAt D'.model 2 = γ
    rw [hmodang, hγ]

end Erdos634.Draft.Wk40
