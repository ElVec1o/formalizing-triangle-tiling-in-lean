import Erdos634.Draft.BeesonFanCore

/-!
# VertexFan, part 2: the ordered fan of the tiles of a `Dissection` at a vertex, with its spokes

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 4), Beeson (arXiv 1206.2229 Lemma 12 first paragraph), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

Wraps the existing `LaczFormalGraphLocal.vertex_fan_interior` and `LaczFormalGraphSide.vertex_fan_side` (cyclic fans of local sectors,
`fan_cycle`) and adds, for a `Dissection`:

* `interior_fan_spokes`: at a vertex `V` of the tiling in the interior of the target the tiles at `V` are listed cyclically
  (`Par (p (e (n+1))) (q (e n))`), the corner angles add to `2 pi`, and the number of distinct edge rays (spokes) at `V` equals the
  number of tiles at `V`.
* `side_fan_spokes`: at a vertex on a side of the target the tiles at `V` form a linear fan (the exterior half-plane is the one
  virtual sector), the angles add to `pi`, and the number of spokes is the number of tiles plus ONE.
* `shared_ray`: consecutive tiles of the fan share a segment of positive length along the common ray.

NOT here: the target-corner version (spokes = tiles + 1, angle sum = the corner angle), which is the same argument with the two
virtual sectors of `LaczFormalGraphCorner.vertex_fan_corner`; see PROGRESS_FAN.md.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonFan

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

variable {N : ℕ}

theorem crs_nonneg_of_secOK {p q : V2} (h : SecOK p q) : 0 ≤ crs p q := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.ge

/-- **Consecutive tiles of a fan share a segment of positive length along the common ray.** -/
theorem shared_ray (D : Dissection N) (V : Plane) (x y : AtV D V) {px qx py qy : V2}
    (hx : SecOK px qx) (hy : SecOK py qy)
    (lx : LocalCone (D.tile x.1) V px qx) (ly : LocalCone (D.tile y.1) V py qy) (hpar : Par py qx) :
    ∃ ε > 0, ptOf V qx ε ≠ V ∧
      segment ℝ V (ptOf V qx ε) ⊆ (D.tile x.1).carrier ∩ (D.tile y.1).carrier := by
  obtain ⟨rx, hrx, hx'⟩ := lx
  obtain ⟨ry, hry, hy'⟩ := ly
  obtain ⟨ε, hε, hd⟩ := exists_ptOf_small V qx (lt_min hrx hry)
  have hdx : dist (ptOf V qx ε) V < rx := lt_of_lt_of_le hd (min_le_left _ _)
  have hdy : dist (ptOf V qx ε) V < ry := lt_of_lt_of_le hd (min_le_right _ _)
  have hcx := crs_nonneg_of_secOK hx
  have hcy := crs_nonneg_of_secOK hy
  have mx : ptOf V qx ε ∈ (D.tile x.1).carrier := by
    rw [hx' _ hdx, toV2_ptOf]
    unfold inCone crs at *
    constructor <;> nlinarith
  have my : ptOf V qx ε ∈ (D.tile y.1).carrier := by
    rw [hy' _ hdy, toV2_ptOf]
    obtain ⟨c, hc, hcq⟩ := hpar.symm.smul
    have h1 : qx.1 = c * py.1 := congrArg Prod.fst hcq
    have h2 : qx.2 = c * py.2 := congrArg Prod.snd hcq
    unfold inCone crs at *
    rw [h1, h2]
    constructor <;> nlinarith [mul_pos hε hc]
  refine ⟨ε, hε, ?_, ?_⟩
  · intro hP
    have h0 : toV2 (ptOf V qx ε - V) = (0, 0) := by rw [hP]; simp [toV2]
    rw [toV2_ptOf] at h0
    apply hx.ne_q
    have a1 : ε * qx.1 = 0 := congrArg Prod.fst h0
    have a2 : ε * qx.2 = 0 := congrArg Prod.snd h0
    exact Prod.ext ((mul_eq_zero.mp a1).resolve_left hε.ne') ((mul_eq_zero.mp a2).resolve_left hε.ne')
  · intro P hP
    exact ⟨(D.tile x.1).convex.segment_subset x.2 mx hP, (D.tile y.1).convex.segment_subset y.2 my hP⟩

/-- **Interior vertex.**  The tiles at a tiling vertex `V` in the interior of the target form a cyclic fan; their corner angles add to
`2 pi`; the number of distinct edge rays (spokes) equals the number of tiles at `V`; consecutive tiles share a segment. -/
theorem interior_fan_spokes (D : Dissection N) (V : Plane) (hV : V ∈ interior D.target.carrier)
    (hvert : ∃ i k, (D.tile i).pts k = V) :
    ∃ (p q : AtV D V → V2) (e : ℕ → AtV D V),
      (∀ s, SecOK (p s) (q s)) ∧ (∀ s, LocalCone (D.tile s.1) V (p s) (q s)) ∧
      (∀ s, wd (p s) (q s) = (D.tile s.1).localAngle V) ∧
      (∀ n, Par (p (e (n + 1))) (q (e n))) ∧ (∀ n, e (n + Fintype.card (AtV D V)) = e n) ∧
      Set.InjOn e (Set.Iio (Fintype.card (AtV D V))) ∧ (∀ s, ∃ j < Fintype.card (AtV D V), e j = s) ∧
      (spokes p q).card = Fintype.card (AtV D V) ∧
      ∑ s, wd (p s) (q s) = 2 * Real.pi ∧
      (∀ n, ∃ ε > 0, ptOf V (q (e n)) ε ≠ V ∧
        segment ℝ V (ptOf V (q (e n)) ε) ⊆ (D.tile (e n).1).carrier ∩ (D.tile (e (n + 1)).1).carrier) := by
  obtain ⟨p, q, e, hok, hloc, hwd, -, hpar, hper, hinj, hsurj⟩ := vertex_fan_interior D V hV hvert
  obtain ⟨i0, k0, hk0⟩ := hvert
  haveI : Nonempty (AtV D V) := ⟨⟨i0, hk0 ▸ subset_convexHull ℝ _ ⟨k0, rfl⟩⟩⟩
  have hdis : Disjoint' p q := tiles_disjoint D V p q hloc
  refine ⟨p, q, e, hok, hloc, hwd, hpar, hper, hinj, hsurj,
    (cyc_spokes_card e hok hdis hpar hper hinj hsurj).1, ?_, fun n => ?_⟩
  · rw [tiles_angle_sum D V p q hwd, D.sum_localAngle_eq V, D.target.localAngle_interior hV]
  · exact shared_ray D V (e n) (e (n + 1)) (hok _) (hok _) (hloc _) (hloc _) (hpar n)

/-- **Vertex on a side of the target.**  The tiles at `V` form a linear fan (cyclic with the exterior half-plane); their angles add
to `pi`; the number of spokes is the number of tiles at `V` plus one. -/
theorem side_fan_spokes (D : Dissection N) (V : Plane) (m : Fin 3) (h0 : D.target.basis.coord m V = 0)
    (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V) (hvert : ∃ i k, (D.tile i).pts k = V) :
    ∃ (pT : V2) (p q : AtV D V → V2) (e : ℕ → Option (AtV D V)),
      pT ≠ 0 ∧ (∀ s, SecOK (p s) (q s)) ∧ (∀ s, LocalCone (D.tile s.1) V (p s) (q s)) ∧
      (∀ s, wd (p s) (q s) = (D.tile s.1).localAngle V) ∧
      (∀ n, Par (extP pT p (e (n + 1))) (extQ pT q (e n))) ∧
      (spokes p q).card = Fintype.card (AtV D V) + 1 ∧
      ∑ s, wd (p s) (q s) = Real.pi := by
  obtain ⟨pT, p, q, e, hpT, hlocT, hok, hloc, hwd, -, hpar, hper, hinj, hsurj⟩ :=
    vertex_fan_side D V m h0 hpos hvert
  classical
  obtain ⟨R, hR, hRT⟩ := hlocT
  have hok' : AllOK (extP pT p) (extQ pT q) := by
    intro o
    rcases o with _ | s
    · exact secOK_ext hpT
    · exact hok s
  have hext : ∀ (t : AtV D V) (z : V2), inInt (-pT.1, -pT.2) pT z → inInt (p t) (q t) z → False := by
    intro t z hz1 hz2
    have hneg : crs pT z < 0 := by
      have := hz1.1; unfold crs at this ⊢; try dsimp only at this; nlinarith
    obtain ⟨rt, hrt, ht⟩ := hloc t
    obtain ⟨ε, hε, hd⟩ := exists_ptOf_small V z (lt_min hrt hR)
    have hds : dist (ptOf V z ε) V < rt := lt_of_lt_of_le hd (min_le_left _ _)
    have hdR : dist (ptOf V z ε) V < R := lt_of_lt_of_le hd (min_le_right _ _)
    have hz2' := hz2
    rw [← inInt_smul_iff hε, ← toV2_ptOf V z ε] at hz2'
    have h1 := mem_interior_of_inInt ht hds hz2'
    have h2 : ptOf V z ε ∈ D.target.carrier := by
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨t.1, interior_subset h1⟩
    have h3 := (hRT _ hdR).mp h2
    rw [toV2_ptOf, inCone_straight_iff] at h3
    unfold crs at h3 hneg
    try dsimp only at h3 hneg
    nlinarith
  have hdisj : Disjoint' (extP pT p) (extQ pT q) := by
    intro o1 o2 hne z ⟨hz1, hz2⟩
    rcases o1 with _ | s <;> rcases o2 with _ | t
    · exact hne rfl
    · exact hext t z hz1 hz2
    · exact hext s z hz2 hz1
    · exact tiles_disjoint D V p q hloc s t (fun h => hne (by rw [h])) z ⟨hz1, hz2⟩
  haveI : Nonempty (Option (AtV D V)) := ⟨none⟩
  obtain ⟨hcard, hsp⟩ := cyc_spokes_card e hok' hdisj hpar hper hinj hsurj
  have hk : 0 < Fintype.card (Option (AtV D V)) := Fintype.card_pos
  have hS : spokes p q = Finset.univ.image (fun o => dirOf (extP pT p o)) := by
    ext d
    constructor
    · intro hd
      rcases Finset.mem_union.mp hd with hd | hd
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_image.mpr ⟨some s, Finset.mem_univ _, rfl⟩
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨j, -, hj⟩ := hsurj (some s)
        have := hpar j
        rw [hj] at this
        exact Finset.mem_image.mpr ⟨e (j + 1), Finset.mem_univ _, (dirOf_eq_of_par this)⟩
    · intro hd
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.mp hd
      rcases o with _ | s
      · obtain ⟨j, -, hj⟩ := hsurj none
        have h1 := hpar (j + Fintype.card (Option (AtV D V)) - 1)
        rw [e_pred e hper hk j, hj] at h1
        rcases hm : e (j + Fintype.card (Option (AtV D V)) - 1) with _ | s'
        · rw [hm] at h1
          exfalso
          have h2 := h1.2
          have : dt (extP pT p none) (extQ pT q none) = -(nsq pT) := by
            show dt (-pT.1, -pT.2) pT = _
            unfold dt nsq; ring
          rw [this] at h2
          have := nsq_pos hpT
          linarith
        · rw [hm] at h1
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s', Finset.mem_univ _, ?_⟩)
          exact (dirOf_eq_of_par h1).symm
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
  refine ⟨pT, p, q, e, hpT, hok, hloc, hwd, hpar, ?_, ?_⟩
  · rw [hS, ← hsp, hcard, Fintype.card_option]
  · rw [tiles_angle_sum D V p q hwd, D.sum_localAngle_eq V, localAngle_of_edge_coords D.target m V h0 hpos]

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.interior_fan_spokes
#print axioms Erdos634.Draft.BeesonFan.side_fan_spokes
