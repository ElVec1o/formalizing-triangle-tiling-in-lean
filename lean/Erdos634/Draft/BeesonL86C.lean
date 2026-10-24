import Erdos634.Draft.BeesonL86B
import Erdos634.Draft.BeesonL83F
import Erdos634.Draft.BeesonL71D

/-!
# Beeson 1206.1974 v7, Cor. 7.3 boundary analogue, BM-L75, STEP B2: the mismatch ray at a boundary vertex points strictly into the target

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2, Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`boundary_hseg`: `F : ExtFan D V Unit` at a vertex `V` in the relative interior of a side, consecutive real tiles `y`, `z` (`Par (F.p z) (F.q y)`), `y` having `V` as a vertex.  Then every segment
`V + t d` (`toV2 d = F.q y`, ending in the target) has its open part in the interior of the target.  Proof: the ray `q y` is the direction of a tile edge `V W` (`q_edge`); `W` lies in the target, so
`coord m W >= 0`; if `coord m W = 0` the ray runs along the side, `wall_adjacent` makes `y` the last tile, contradicting that `z` follows `y` (`tile_first_ray_not_virtual`).  So `coord m (V + t d) = t g d > 0`, and all
barycentric coordinates of an open-segment point are positive.  This replaces the `fan_crs_pos` angle count of the interior case; it needs no half-fan data.
`leftMax_boundary`: left-maximality at a point outside the interior of the target is free.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonL86

variable {N : ℕ}

theorem toV2_inj2 {a b : Plane} (h : toV2 a = toV2 b) : a = b := by
  have h0 : a 0 = b 0 := congrArg Prod.fst h
  have h1 : a 1 = b 1 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem coord_add_vec (f : Plane →ᵃ[ℝ] ℝ) (V d : Plane) : f (V + d) = f V + f.linear d := by
  have := f.map_vadd V d
  rw [vadd_eq_add, vadd_eq_add] at this
  rw [add_comm V d, this, add_comm]

theorem leftMax_boundary (D : Dissection N) {V : Plane} (m : Fin 3) (h0 : D.target.basis.coord m V = 0) (Y : Plane) :
    LeftMax D V Y := by
  rintro ⟨U, ⟨-, -, -, -, hopen⟩, hV⟩
  have := (D.target.mem_interior_iff_coord_pos V).mp (hopen hV) m
  rw [h0] at this
  exact lt_irrefl _ this

theorem boundary_hseg {D : Dissection N} {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V)
    (y z : AtV D V) (hpar : Par (F.p z) (F.q y)) (hvy : ∃ k, (D.tile y.1).pts k = V) :
    ∀ d : Plane, d ≠ 0 → toV2 d = F.q y → ∀ t : ℝ, 0 < t → V + t • d ∈ D.target.carrier →
      openSegment ℝ V (V + t • d) ⊆ interior D.target.carrier := by
  intro d hd0 hdq t ht hW'
  obtain ⟨dy, my, hdy, aY, tY⟩ := q_edge (D.tile y.1) (F.hspec y) hvy (F.hok y)
  have hdd : d = dy := toV2_inj2 (hdq.trans hdy.symm)
  subst hdd
  have hcarr : ∀ (i : Fin N) (k : Fin 3), (D.tile i).pts k ∈ D.target.carrier := by
    intro i k; rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, pts_mem_carrier _ k⟩
  have hWc : V + (1 : ℝ) • d ∈ D.target.carrier := by
    rcases aY with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← h]; exact hcarr _ _
    · rw [← h]; exact hcarr _ _
  set g := (D.target.basis.coord m).linear with hg
  have hWm : D.target.basis.coord m (V + (1 : ℝ) • d) = g d := by
    rw [coord_add_vec, h0, zero_add, one_smul]
  have hnn : 0 ≤ g d := by
    rw [← hWm]
    have := hWc
    rw [D.target.carrier_eq_nonneg_coord] at this
    exact this m
  have hgpos : 0 < g d := by
    rcases hnn.eq_or_lt with h | h
    · exfalso
      have hWV : V + (1 : ℝ) • d ≠ V := by
        intro h'
        apply hd0
        have : (1 : ℝ) • d = 0 := by simpa using h'
        simpa using this
      have hw := wall_adjacent F m h0 hpos hWc (by rw [hWm]; exact h.symm) hWV y
      have hq : toV2 (V + (1 : ℝ) • d - V) = F.q y := by
        rw [← hdq]; congr 1; abel_nf; simp
      have hpe := hw.1 hq
      exact tile_first_ray_not_virtual F z () (hpar.trans hpe.symm)
    · exact h
  have hWt : D.target.basis.coord m (V + t • d) = t * g d := by
    rw [coord_add_vec, h0, zero_add, map_smul, smul_eq_mul]
  rintro R ⟨a, b, ha, hb, hab, hRe⟩
  rw [D.target.mem_interior_iff_coord_pos]
  have hl : R = AffineMap.lineMap V (V + t • d) b := by
    rw [← hRe, AffineMap.lineMap_apply]
    have : a = 1 - b := by linarith
    subst this
    simp
    module
  have hne : ∀ j, D.target.basis.coord j R =
      D.target.basis.coord j V + b * (D.target.basis.coord j (V + t • d) - D.target.basis.coord j V) := by
    intro j
    rw [hl, AffineMap.apply_lineMap]
    simp [AffineMap.lineMap_apply]
    ring
  have hWn := hW'
  rw [D.target.carrier_eq_nonneg_coord] at hWn
  intro j
  rw [hne j]
  by_cases hj : j = m
  · subst hj
    rw [h0, hWt]
    have : 0 < t * g d := mul_pos ht hgpos
    nlinarith
  · have hv := hpos j hj
    have hw := hWn j
    have : a = 1 - b := by linarith
    subst this
    nlinarith [mul_nonneg hb.le hw]

end Erdos634.Draft.BeesonL86

#print axioms Erdos634.Draft.BeesonL86.leftMax_boundary
#print axioms Erdos634.Draft.BeesonL86.boundary_hseg
