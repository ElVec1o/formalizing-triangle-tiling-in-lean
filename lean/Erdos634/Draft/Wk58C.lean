import Erdos634.Draft.Wk58A
import Erdos634.Draft.Wk58B

/-!
# Wk58C: a list of lattice cells of a frame, assembled into a labelled dissection with a defect (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, pp. 334-335); assembly pattern Wk43C (`assemble_list`, there for 3-tile fans and regularity;
here one tile per cell and the defect `#alpha - #beta` is carried instead of regularity, because a triangle piece is not regular by itself).

* `cell_iso`: if `|u|, |w|, |u - w|` are the model distances between the slots `pi 0, pi 1, pi 2`, every cell tile of the frame is isometric to the model, slot `k` to `pi k`.
* `ld_cells`: for a list of cells with pairwise disjoint interiors, `LD M0 (union of the cell carriers) (sum of the per-cell defects)`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43

namespace Erdos634.Draft.Wk58

theorem LD.congr_d {M0 : Tri} {R : Set Plane} {d d' : Plane → ℤ} (h : LD M0 R d) (hd : ∀ X, d X = d' X) : LD M0 R d' := by
  obtain ⟨N, C, idx, m, r, a, c⟩ := h
  exact ⟨N, C, idx, m, r, a, fun X => (c X).trans (hd X)⟩

theorem LD.congr_R {M0 : Tri} {R R' : Set Plane} {d : Plane → ℤ} (h : LD M0 R d) (hR : R = R') : LD M0 R' d := by
  subst hR; exact h

theorem dist_pq {u w : Plane} (V : Plane) (p q p' q' : ℝ) :
    dist (pq V u w p q) (pq V u w p' q') = ‖(p - p') • u + (q - q') • w‖ := by
  rw [dist_eq_norm, pq_sub]

theorem d01 {u w : Plane} (V : Plane) (t : Bool) (a b : ℤ) : dist (sPt V u w t a b 0) (sPt V u w t a b 1) = ‖u‖ := by
  rw [dist_eq_norm]
  cases t
  · have : sPt V u w false a b 0 - sPt V u w false a b 1 = -u := by unfold sPt pq; simp [svert]; module
    rw [this, norm_neg]
  · have : sPt V u w true a b 0 - sPt V u w true a b 1 = u := by unfold sPt pq; simp [svert]; module
    rw [this]

theorem d12 {u w : Plane} (V : Plane) (t : Bool) (a b : ℤ) : dist (sPt V u w t a b 1) (sPt V u w t a b 2) = ‖u - w‖ := by
  rw [dist_eq_norm]
  cases t
  · have : sPt V u w false a b 1 - sPt V u w false a b 2 = u - w := by unfold sPt pq; simp [svert]; module
    rw [this]
  · have : sPt V u w true a b 1 - sPt V u w true a b 2 = -(u - w) := by unfold sPt pq; simp [svert]; module
    rw [this, norm_neg]

theorem d20 {u w : Plane} (V : Plane) (t : Bool) (a b : ℤ) : dist (sPt V u w t a b 2) (sPt V u w t a b 0) = ‖w‖ := by
  rw [dist_eq_norm]
  cases t
  · have : sPt V u w false a b 2 - sPt V u w false a b 0 = w := by unfold sPt pq; simp [svert]; module
    rw [this]
  · have : sPt V u w true a b 2 - sPt V u w true a b 0 = -w := by unfold sPt pq; simp [svert]; module
    rw [this, norm_neg]

theorem cell_iso {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (M0 : Tri) (π : Equiv.Perm (Fin 3))
    (hu : ‖u‖ = dist (M0.pts (π 0)) (M0.pts (π 1))) (hw : ‖w‖ = dist (M0.pts (π 0)) (M0.pts (π 2)))
    (huw : ‖u - w‖ = dist (M0.pts (π 1)) (M0.pts (π 2))) (t : Bool) (a b : ℤ) :
    ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((fcell hK V t a b).pts k) = M0.pts (π k) := by
  have key := Erdos634.Draft.LaczFormal.RG.iso_of_dist3 (T := fcell hK V t a b) (U := M0.relabel π)
  have hU : ∀ k, (M0.relabel π).pts k = M0.pts (π k) := fun k => rfl
  refine key ?_ ?_ ?_
  · rw [hU, hU, fcell_pts, fcell_pts, ← hu]; exact d01 V t a b
  · rw [hU, hU, fcell_pts, fcell_pts, ← huw]; exact d12 V t a b
  · rw [hU, hU, fcell_pts, fcell_pts, dist_comm (M0.pts (π 2)) (M0.pts (π 0)), ← hw]; exact d20 V t a b

section lists
variable {u w : Plane} (hK : 0 < cross2 u w) (V : Plane)

theorem cset_closed (c : Bool × ℤ × ℤ) : IsClosed (cset hK V c) := fcell_closed hK V _ _ _

theorem closed_biUnion_cset (l : List (Bool × ℤ × ℤ)) : IsClosed (⋃ c ∈ l, cset hK V c) :=
  (l.finite_toSet).isClosed_biUnion (fun c _ => cset_closed hK V c)

theorem disj_biUnion_cset (A : Set Plane) (l : List (Bool × ℤ × ℤ))
    (h : ∀ c ∈ l, Disjoint (interior (cset hK V c)) (interior A)) :
    Disjoint (interior (⋃ c ∈ l, cset hK V c)) (interior A) := by
  induction l with
  | nil => simp
  | cons c0 l ih =>
    have e : (⋃ c ∈ c0 :: l, cset hK V c) = cset hK V c0 ∪ ⋃ c ∈ l, cset hK V c := by
      ext x; simp
    rw [e]
    exact interior_union_disj (cset_closed hK V c0) (closed_biUnion_cset hK V l)
      (h c0 (List.mem_cons_self ..)) (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

/-- the defect of one cell: `[slot (pi^-1 0) = X] - [slot (pi^-1 1) = X]`. -/
noncomputable def dcell (u w V : Plane) (π : Equiv.Perm (Fin 3)) (c : Bool × ℤ × ℤ) (X : Plane) : ℤ :=
  open Classical in
  (if sPt V u w c.1 c.2.1 c.2.2 (π.symm 0) = X then 1 else 0) - (if sPt V u w c.1 c.2.1 c.2.2 (π.symm 1) = X then 1 else 0)

theorem ld_cells (M0 : Tri) (π : Equiv.Perm (Fin 3))
    (hu : ‖u‖ = dist (M0.pts (π 0)) (M0.pts (π 1))) (hw : ‖w‖ = dist (M0.pts (π 0)) (M0.pts (π 2)))
    (huw : ‖u - w‖ = dist (M0.pts (π 1)) (M0.pts (π 2))) (l : List (Bool × ℤ × ℤ))
    (hp : l.Pairwise (fun c c' => Disjoint (interior (cset hK V c)) (interior (cset hK V c')))) :
    LD M0 (⋃ c ∈ l, cset hK V c) (fun X => (l.map (fun c => dcell u w V π c X)).sum) := by
  induction l with
  | nil =>
    have := LD.empty M0
    refine LD.congr_R this ?_
    simp
  | cons c0 l ih =>
    obtain ⟨hh0, hh1⟩ := List.pairwise_cons.mp hp
    have h1 := ld_tile (M0 := M0) (fcell hK V c0.1 c0.2.1 c0.2.2) π
      (cell_iso hK V M0 π hu hw huw c0.1 c0.2.1 c0.2.2).choose (cell_iso hK V M0 π hu hw huw c0.1 c0.2.1 c0.2.2).choose_spec
    have h2 := ih hh1
    have hd : Disjoint (interior (fcell hK V c0.1 c0.2.1 c0.2.2).carrier) (interior (⋃ c ∈ l, cset hK V c)) :=
      (disj_biUnion_cset hK V (cset hK V c0) l (fun c hc => (hh0 c hc).symm)).symm
    have h3 := LD.union h1 h2 hd
    refine LD.congr_d (LD.congr_R h3 ?_) ?_
    · ext x; simp [cset]
    · intro X
      simp only [List.map_cons, List.sum_cons, dcell, fcell_pts]

end lists

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.cell_iso
#print axioms Erdos634.Draft.Wk58.ld_cells
