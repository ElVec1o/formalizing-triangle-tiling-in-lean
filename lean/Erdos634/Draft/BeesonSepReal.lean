import Erdos634.Dissection
import Erdos634.RouteOneThroughEdge
import Erdos634.Draft.BeesonCol6Step

/-!
# `Sep` from `Dissection.interiors_disjoint`  (the open hypothesis of Beeson 1206.2229 v4, Lemmas 29, 30)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Sect. 9, proof of Lemma 29: "S ∪ T is a parallelogram"),
Beeson-Rosu, Laczkovich (DCG 48 (2012)), Beeson-Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

`BeesonCol6Step.Sep v` ("two tiles sharing an edge have their third vertices strictly on opposite sides of it") was
carried as a HYPOTHESIS by `lemma29_parallel`, `lemma30_lattice`.  Here it is DERIVED for the tiles of any
`Dissection N` (any dissection, edge-to-edge not needed; the two tiles only have to share the two endpoints of the edge):
the midpoint of the shared edge is an edge point of both tiles (coordinates `0, 1/2, 1/2`), `Dissection.leftDir_antiparallel`
(from `interiors_disjoint`) makes the two left-directions negatively proportional, and the sign of the third vertex
against the left-direction is positive (`left_pos`).
* `Dissection.shared_edge_opposite` (Plane form), `sep_of_dissection` : `Sep` for `v i k = ((tile i).pts k 0, (tile i).pts k 1)`.
-/

namespace Erdos634.BeesonSep
open Erdos634.Geometry

theorem cross_smul_left' (t : ℝ) (u v : Plane) : cross (t • u) v = t * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

theorem cr_base (a b R : Plane) : cross (b - a) (R - a) = cross (b - a) (R - b) := by
  simp only [cross, PiLp.sub_apply]; ring

theorem mid_coords (T : Tri) {a b r : Fin 3} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) :
    T.basis.coord r (midpoint ℝ (T.pts a) (T.pts b)) = 0 ∧
    ∀ j, j ≠ r → 0 < T.basis.coord j (midpoint ℝ (T.pts a) (T.pts b)) := by
  have hcne : ∀ i j : Fin 3, i ≠ j → T.basis.coord i (T.pts j) = 0 :=
    fun i j h => T.basis.coord_apply_ne h
  have hceq : ∀ i : Fin 3, T.basis.coord i (T.pts i) = 1 := fun i => T.basis.coord_apply_eq i
  have key : ∀ a b r j : Fin 3, a ≠ b → a ≠ r → b ≠ r → j ≠ r → j = a ∨ j = b := by decide
  refine ⟨?_, ?_⟩
  · rw [Erdos634.RouteOne.coord_midpoint, hcne r b hbr.symm, hcne r a har.symm]; ring
  · intro j hj
    rcases key a b r j hab har hbr hj with rfl | rfl
    · rw [Erdos634.RouteOne.coord_midpoint, hcne j b hab, hceq j]; norm_num
    · rw [Erdos634.RouteOne.coord_midpoint, hcne j a hab.symm, hceq j]; norm_num

theorem left_pos (T : Tri) (m : Fin 3) : 0 < cross (T.leftDir (m+1)) (T.pts m - T.pts (m+1)) := by
  have hidx : (m + 1) + 2 = m := by fin_cases m <;> rfl
  have h := T.coord_mul_det (m+1) (T.pts m)
  have h1 : T.basis.coord m (T.pts m) = 1 := T.basis.coord_apply_eq m
  rw [hidx, h1, one_mul] at h
  have hd := T.det_ne_zero
  unfold Tri.leftDir
  split_ifs with hpos
  · have e : (m + 1 + 1 : Fin 3) = m + 1 + 1 := rfl
    rw [← h]; exact hpos
  · have hneg : T.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
    have e : T.pts (m + 1) - T.pts (m + 1 + 1) = -(T.pts (m + 1 + 1) - T.pts (m + 1)) := by abel
    rw [e, cross_neg_left, ← h]; linarith

theorem tile_side (T : Tri) {a b r : Fin 3} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) :
    ∃ σ : ℝ, σ ≠ 0 ∧ T.leftDir (r+1) = σ • (T.pts b - T.pts a) ∧
      0 < σ * cross (T.pts b - T.pts a) (T.pts r - T.pts a) := by
  have key : ∀ a b r : Fin 3, a ≠ b → a ≠ r → b ≠ r →
      (a = r+1 ∧ b = r+1+1) ∨ (a = r+1+1 ∧ b = r+1) := by decide
  have hL := left_pos T r
  rcases T.leftDir_eq_or (r+1) with h | h <;> rcases key a b r hab har hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨1, one_ne_zero, by rw [one_smul]; exact h, ?_⟩
    rw [h] at hL; rw [one_mul]; exact hL
  · refine ⟨-1, by norm_num, ?_, ?_⟩
    · rw [h]; rw [neg_smul, one_smul]; congr 1; abel
    · have e : T.leftDir (r+1) = (-1:ℝ) • (T.pts (r+1) - T.pts (r+1+1)) := by
        rw [h, neg_smul, one_smul]; abel
      rw [e, cross_smul_left'] at hL
      have := cr_base (T.pts (r+1+1)) (T.pts (r+1)) (T.pts r)
      rw [this]; exact hL
  · refine ⟨-1, by norm_num, ?_, ?_⟩
    · rw [h, neg_smul, one_smul]
    · rw [h, cross_neg_left] at hL
      rw [neg_one_mul]; exact hL
  · refine ⟨1, one_ne_zero, ?_, ?_⟩
    · rw [one_smul, h]; abel
    · rw [one_mul]
      have e : T.leftDir (r+1) = T.pts (r+1) - T.pts (r+1+1) := by rw [h]; abel
      rw [e] at hL
      have := cr_base (T.pts (r+1+1)) (T.pts (r+1)) (T.pts r)
      rw [this]; exact hL

theorem Dissection_shared_edge_opposite {N : ℕ} (D : Dissection N) {i j : Fin N} (hij : i ≠ j)
    {a b r a' b' r' : Fin 3} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r)
    (hab' : a' ≠ b') (har' : a' ≠ r') (hbr' : b' ≠ r')
    (e1 : (D.tile i).pts a = (D.tile j).pts a') (e2 : (D.tile i).pts b = (D.tile j).pts b') :
    cross ((D.tile i).pts b - (D.tile i).pts a) ((D.tile i).pts r - (D.tile i).pts a) *
      cross ((D.tile i).pts b - (D.tile i).pts a) ((D.tile j).pts r' - (D.tile i).pts a) < 0 := by
  obtain ⟨h0i, hpi⟩ := mid_coords (D.tile i) hab har hbr
  obtain ⟨h0j, hpj⟩ := mid_coords (D.tile j) hab' har' hbr'
  rw [← e1, ← e2] at h0j hpj
  obtain ⟨c, hc, hcd⟩ := D.leftDir_antiparallel hij h0i hpi h0j hpj
  obtain ⟨σ, hσ, hld, hpos⟩ := tile_side (D.tile i) hab har hbr
  obtain ⟨τ, hτ, hld', hpos'⟩ := tile_side (D.tile j) hab' har' hbr'
  rw [← e1, ← e2] at hld' hpos'
  have hu : (D.tile i).pts b - (D.tile i).pts a ≠ 0 := by
    intro h
    exact hab ((D.tile i).indep.injective (sub_eq_zero.mp h).symm)
  have hτσ : τ = c * σ := by
    rw [hld', hld, smul_smul] at hcd
    have : (τ - c * σ) • ((D.tile i).pts b - (D.tile i).pts a) = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr hcd
    rcases smul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hu
  rw [hτσ] at hpos'
  set si := cross ((D.tile i).pts b - (D.tile i).pts a) ((D.tile i).pts r - (D.tile i).pts a)
  set sj := cross ((D.tile i).pts b - (D.tile i).pts a) ((D.tile j).pts r' - (D.tile i).pts a)
  by_contra hcon
  push_neg at hcon
  have hP := mul_pos hpos hpos'
  have : σ * si * (c * σ * sj) = c * σ ^ 2 * (si * sj) := by ring
  rw [this] at hP
  have h2 : 0 ≤ σ ^ 2 * (si * sj) := mul_nonneg (sq_nonneg σ) hcon
  nlinarith

open Erdos634.BeesonCol6 in
/-- the tiles of a dissection as `ℝ × ℝ` triples -/
noncomputable def vv {N : ℕ} (D : Dissection N) : Fin N → Fin 3 → ℝ × ℝ :=
  fun i k => ((D.tile i).pts k 0, (D.tile i).pts k 1)

open Erdos634.BeesonCol6 in
/-- **`Sep` for every dissection** (derived from `interiors_disjoint`). -/
theorem sep_of_dissection {N : ℕ} (D : Dissection N) : Sep (vv D) := by
  intro i j p q p' q' r r' hij hpq hpr hqr hpq' hpr' hqr' h1 h2
  have pe : ∀ {i j : Fin N} {k l : Fin 3}, vv D i k = vv D j l → (D.tile i).pts k = (D.tile j).pts l := by
    intro i j k l h
    simp only [vv, Prod.mk.injEq] at h
    ext m; fin_cases m
    · exact h.1
    · exact h.2
  have := Dissection_shared_edge_opposite D hij hpq hpr hqr hpq' hpr' hqr' (pe h1) (pe h2)
  simpa [Erdos634.BeesonCol6.cr, vv, cross] using this

end Erdos634.BeesonSep
