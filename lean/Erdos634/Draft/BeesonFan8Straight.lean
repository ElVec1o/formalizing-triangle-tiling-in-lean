import Erdos634.Draft.BeesonFan8Order

/-!
# SpokeLabels 8, part 3: the virtual sector of a side fan is straight; no pair of tiles lies across a ray on the side line

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Lemma 31), Beeson, Laczkovich, Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `virtual_straight`: for `F : ExtFan D V Unit` at a vertex on a side (`coord m V = 0`, other coordinates positive), `qe () = -l * pe ()` with `l > 0`.
* `Tgt_halfplane`: `crs (pe ()) z > 0 -> z not in F.Tgt`.
* `no_pair_across`: two tile sectors `(a1,b1)`, `(a2,b2)` of the fan with `b1`, `a2` both positive multiples of a ray `d` with `crs (pe ()) d = 0` cannot both exist.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem virtual_straight {D : Dissection N} {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V) :
    ∃ l : ℝ, 0 < l ∧ F.qe () = (-(l * (F.pe ()).1), -(l * (F.pe ()).2)) := by
  have hsum := F.hsum
  have hT : ∑ s : AtV D V, wd (F.p s) (F.q s) = Real.pi := by
    rw [tiles_angle_sum D V F.p F.q F.hwd, D.sum_localAngle_eq V, localAngle_of_edge_coords D.target m V h0 hpos]
  rw [hT, Fintype.sum_unique] at hsum
  have hw : wd (F.pe ()) (F.qe ()) = Real.pi := by
    have : (default : Unit) = () := rfl
    rw [this] at hsum; linarith
  have h1 : (cz (F.pe ()) (F.qe ())).re < 0 ∧ (cz (F.pe ()) (F.qe ())).im = 0 :=
    Complex.arg_eq_pi_iff.mp hw
  have hcrs : crs (F.pe ()) (F.qe ()) = 0 := h1.2
  have hdt : dt (F.pe ()) (F.qe ()) < 0 := h1.1
  have hq := (F.hokE ()).ne_q
  have hp := (F.hokE ()).ne_p
  have hpar : Par (F.qe ()) (-(F.pe ()).1, -(F.pe ()).2) := by
    refine ⟨?_, ?_⟩ <;> simp only [crs, dt] at hcrs hdt ⊢ <;> nlinarith
  obtain ⟨c, hc, hcq⟩ := hpar.smul
  refine ⟨c, hc, ?_⟩
  rw [hcq]; ext <;> simp

theorem Tgt_halfplane {D : Dissection N} {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V) {z : V2}
    (hz : 0 < crs (F.pe ()) z) : z ∉ F.Tgt := by
  obtain ⟨l, hl, hq⟩ := virtual_straight F m h0 hpos
  apply F.hextT ()
  refine ⟨hz, ?_⟩
  rw [hq]
  unfold crs at *
  dsimp only at *
  nlinarith

/-- No two tile sectors can lie on the two sides of a ray `d` on the line of the virtual sector. -/
theorem no_pair_across {D : Dissection N} {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V)
    (x y : AtV D V) {d : V2} (hd : crs (F.pe ()) d = 0) (hd0 : d ≠ 0)
    (hx : Par (F.q x) d) (hy : Par (F.p y) d) : False := by
  have hpe := (F.hokE ()).ne_p
  have hsq := crs_dt_sq (F.pe ()) d
  have hn : 0 < nsq (F.pe ()) * nsq d := mul_pos (nsq_pos hpe) (nsq_pos hd0)
  have hdt : dt (F.pe ()) d ≠ 0 := by
    intro h; rw [hd, h] at hsq; nlinarith
  obtain ⟨cx, hcx, hxd⟩ := hx.symm.smul
  obtain ⟨cy, hcy, hyd⟩ := hy.symm.smul
  rcases lt_or_gt_of_ne hdt with hneg | hposd
  · -- use the sector of x, with d on its second ray
    obtain ⟨δ, hδ, H⟩ := exists_right_dir (F.hok x) hcx hxd
    have hz := H (δ / 2) (by positivity) (by linarith)
    have hT := F.tile_cone_sub x ⟨hz.1.le, hz.2.le⟩
    apply Tgt_halfplane F m h0 hpos _ hT
    have e : crs (F.pe ()) (d.1 + δ / 2 * (F.q x).2, d.2 + δ / 2 * (-(F.q x).1)) = δ / 2 * (-(dt (F.pe ()) (F.q x))) + crs (F.pe ()) d := by
      unfold crs dt; dsimp only; ring
    rw [e, hd]
    have : dt (F.pe ()) d = cx * dt (F.pe ()) (F.q x) := by
      rw [hxd]; unfold dt; dsimp only; ring
    have hqd : dt (F.pe ()) (F.q x) < 0 := by
      by_contra h; push_neg at h; nlinarith [mul_nonneg hcx.le h]
    nlinarith
  · obtain ⟨δ, hδ, H⟩ := exists_left_dir (F.hok y) hcy hyd
    have hz := H (δ / 2) (by positivity) (by linarith)
    have hT := F.tile_cone_sub y ⟨hz.1.le, hz.2.le⟩
    apply Tgt_halfplane F m h0 hpos _ hT
    have e : crs (F.pe ()) (d.1 + δ / 2 * (-(F.p y).2), d.2 + δ / 2 * (F.p y).1) = δ / 2 * (dt (F.pe ()) (F.p y)) + crs (F.pe ()) d := by
      unfold crs dt; dsimp only; ring
    rw [e, hd]
    have : dt (F.pe ()) d = cy * dt (F.pe ()) (F.p y) := by
      rw [hyd]; unfold dt; dsimp only; ring
    have hpd : 0 < dt (F.pe ()) (F.p y) := by
      by_contra h; push_neg at h; nlinarith [mul_nonneg hcy.le (neg_nonneg.mpr h)]
    nlinarith

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.no_pair_across
