import Erdos634.Draft.BeesonFan7Full

/-!
# SpokeLabels, part 4: a tile that fills the corner angle of the target has both its other vertices on the boundary of the target
(Beeson-Rosu Lemma 31, step 1: "Tile 1 filling a corner puts QR on a side")

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `frontier_of_ray`: a point of a triangle `T` lying on the ray from the vertex `T.pts j` through another vertex is on the frontier.
* `corner_tile_edges_on_sides`: for a `Dissection` `D`, a tile `i` with a vertex `D.tile i .pts k` at a corner `D.target.pts j` of the target and with
  local angle equal to the target's local angle there, the other two vertices of the tile lie on the frontier of the target.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

theorem pts_mem_carrier (T : Tri) (k : Fin 3) : T.pts k ∈ T.carrier :=
  subset_convexHull ℝ _ ⟨k, rfl⟩

theorem frontier_of_ray (T : Tri) (j m : Fin 3) (hm : m ≠ j) (W : Plane) (hW : W ∈ T.carrier) (c : ℝ)
    (h : toV2 (W - T.pts j) = (c * (toV2 (T.pts m - T.pts j)).1, c * (toV2 (T.pts m - T.pts j)).2)) :
    W ∈ frontier T.carrier := by
  have hex : ∀ j m : Fin 3, ∃ m' : Fin 3, m' ≠ j ∧ m' ≠ m := by decide
  obtain ⟨m', h1, h2⟩ := hex j m
  have hWl : W = AffineMap.lineMap (T.pts j) (T.pts m) c := by
    have a0 := congrArg Prod.fst h
    have a1 := congrArg Prod.snd h
    simp only [toV2, PiLp.sub_apply] at a0 a1
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]; linarith
    · simp [AffineMap.lineMap_apply]; linarith
  have hc : T.basis.coord m' W = 0 := by
    rw [hWl, AffineMap.apply_lineMap]
    have e1 : T.basis.coord m' (T.pts j) = 0 := T.basis.coord_apply_ne h1
    have e2 : T.basis.coord m' (T.pts m) = 0 := T.basis.coord_apply_ne h2
    rw [e1, e2]; simp
  refine ⟨?_, ?_⟩
  · rw [T.isCompact.isClosed.closure_eq]; exact hW
  · intro hint
    have := (T.mem_interior_iff_coord_pos W).mp hint m'
    linarith

/-- The vertex sector of a triangle at the vertex `T.pts j` is one of the two edge-vector orders. -/
theorem sectorSpec_vertex_at {T : Tri} {j : Fin 3} {p q : V2} (h : SectorSpec T (T.pts j) p q) :
    (p = toV2 (T.pts (j + 1) - T.pts j) ∧ q = toV2 (T.pts (j + 2) - T.pts j)) ∨
    (p = toV2 (T.pts (j + 2) - T.pts j) ∧ q = toV2 (T.pts (j + 1) - T.pts j)) := by
  rcases h with ⟨k, hk, hh⟩ | ⟨hn, -⟩
  · have : k = j := T.indep.injective hk
    subst this; exact hh
  · exact absurd rfl (hn j)

theorem crs_pos_of_vertex_sector {T : Tri} {j : Fin 3} {p q : V2} (hs : SecOK p q) (h : SectorSpec T (T.pts j) p q) :
    0 < crs p q := by
  have hd : cross (T.edgeVec j) (T.edgeVec' j) = T.det := T.cross_edgeVec j
  have hdet := T.det_ne_zero
  have hne : crs p q ≠ 0 := by
    rcases sectorSpec_vertex_at h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [crs_toV2]; exact fun h0 => hdet (by rw [← hd]; exact h0)
    · rw [crs_toV2]; intro h0
      have h0' : cross (T.edgeVec' j) (T.edgeVec j) = 0 := h0
      have e : cross (T.edgeVec j) (T.edgeVec' j) = - cross (T.edgeVec' j) (T.edgeVec j) := cross_swap _ _
      apply hdet; rw [← hd, e, h0']; simp
  rcases hs with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd h1 hne

variable {N : ℕ}

theorem tile_cone_sub_target (D : Dissection N) (i : Fin N) {V : Plane} {p q pT qT : V2}
    (hl : LocalCone (D.tile i) V p q) (hlT : LocalCone D.target V pT qT) {z : V2} (hz : inCone p q z) :
    inCone pT qT z := by
  obtain ⟨r1, hr1, e1⟩ := hl
  obtain ⟨r2, hr2, e2⟩ := hlT
  obtain ⟨ε, hε, hd⟩ := exists_ptOf_small V z (lt_min hr1 hr2)
  have d1 : dist (ptOf V z ε) V < r1 := lt_of_lt_of_le hd (min_le_left _ _)
  have d2 : dist (ptOf V z ε) V < r2 := lt_of_lt_of_le hd (min_le_right _ _)
  have hin : ptOf V z ε ∈ (D.tile i).carrier := by
    rw [e1 _ d1, toV2_ptOf, inCone_smul_iff hε]; exact hz
  have hT : ptOf V z ε ∈ D.target.carrier := by
    rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, hin⟩
  have := (e2 _ d2).mp hT
  rw [toV2_ptOf, inCone_smul_iff hε] at this
  exact this

/-- **Step 1 of Beeson-Rosu Lemma 31.**  A tile with a vertex at a corner of the target and the full corner angle there has its other two
vertices on the frontier of the target (its two edges at the corner lie on the two sides). -/
theorem corner_tile_edges_on_sides (D : Dissection N) (j : Fin 3) (i : Fin N) (k : Fin 3)
    (hk : (D.tile i).pts k = D.target.pts j)
    (hang : (D.tile i).localAngle (D.target.pts j) = D.target.localAngle (D.target.pts j)) :
    (D.tile i).pts (k + 1) ∈ frontier D.target.carrier ∧ (D.tile i).pts (k + 2) ∈ frontier D.target.carrier := by
  obtain ⟨pT, qT, hsT, hlT, hwT, hspT⟩ := corner_sector D.target j
  obtain ⟨p, q, hs, hl, hw, hsp⟩ := corner_sector (D.tile i) k
  rw [hk] at hl hw hsp
  have hT : 0 < crs pT qT := crs_pos_of_vertex_sector hsT hspT
  have hcr : 0 ≤ crs p q := crs_nonneg_of_secOK hs
  have hpin : inCone p q p := ⟨by unfold crs; linarith, hcr⟩
  have hqin : inCone p q q := ⟨hcr, by unfold crs; linarith⟩
  have hfull : wd p q = wd pT qT := by rw [hw, hang, hwT]
  obtain ⟨hP, hQ⟩ := cone_full_rays hT hs (tile_cone_sub_target D i hl hlT hpin) (tile_cone_sub_target D i hl hlT hqin) hfull
  -- the tile vertices as the two vectors
  have hsp' : SectorSpec (D.tile i) ((D.tile i).pts k) p q := by rw [hk]; exact hsp
  have hspec := sectorSpec_vertex_at hsp'
  rw [hk] at hspec
  have hsT' := sectorSpec_vertex_at hspT
  -- every tile vertex lies in the target
  have hmem : ∀ m, (D.tile i).pts m ∈ D.target.carrier := by
    intro m
    rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, pts_mem_carrier _ m⟩
  -- a parallel vector gives a frontier point
  have key : ∀ (W : Plane) (u : V2), W ∈ D.target.carrier → toV2 (W - D.target.pts j) = u →
      ((Par u pT ∧ pT = toV2 (D.target.pts (j + 1) - D.target.pts j)) ∨ (Par u pT ∧ pT = toV2 (D.target.pts (j + 2) - D.target.pts j)) ∨
       (Par u qT ∧ qT = toV2 (D.target.pts (j + 1) - D.target.pts j)) ∨ (Par u qT ∧ qT = toV2 (D.target.pts (j + 2) - D.target.pts j))) →
      W ∈ frontier D.target.carrier := by
    intro W u hW hu hcases
    rcases hcases with ⟨hpar, hv⟩ | ⟨hpar, hv⟩ | ⟨hpar, hv⟩ | ⟨hpar, hv⟩
    all_goals
      obtain ⟨c, -, hc⟩ := hpar.smul
      rw [hv] at hc
    · exact frontier_of_ray D.target j (j + 1) (fin3_ne_one j) W hW c (by rw [hu]; exact hc)
    · exact frontier_of_ray D.target j (j + 2) (fin3_ne_two j) W hW c (by rw [hu]; exact hc)
    · exact frontier_of_ray D.target j (j + 1) (fin3_ne_one j) W hW c (by rw [hu]; exact hc)
    · exact frontier_of_ray D.target j (j + 2) (fin3_ne_two j) W hW c (by rw [hu]; exact hc)
  have hpT' : (pT = toV2 (D.target.pts (j + 1) - D.target.pts j)) ∨ (pT = toV2 (D.target.pts (j + 2) - D.target.pts j)) := by
    rcases hsT' with ⟨a, -⟩ | ⟨a, -⟩
    · exact Or.inl a
    · exact Or.inr a
  have hqT' : (qT = toV2 (D.target.pts (j + 1) - D.target.pts j)) ∨ (qT = toV2 (D.target.pts (j + 2) - D.target.pts j)) := by
    rcases hsT' with ⟨-, a⟩ | ⟨-, a⟩
    · exact Or.inr a
    · exact Or.inl a
  have hPcase : ∀ W, toV2 (W - D.target.pts j) = p → W ∈ D.target.carrier → W ∈ frontier D.target.carrier := by
    intro W hWp hW
    refine key W p hW hWp ?_
    rcases hpT' with h | h
    · exact Or.inl ⟨hP, h⟩
    · exact Or.inr (Or.inl ⟨hP, h⟩)
  have hQcase : ∀ W, toV2 (W - D.target.pts j) = q → W ∈ D.target.carrier → W ∈ frontier D.target.carrier := by
    intro W hWq hW
    refine key W q hW hWq ?_
    rcases hqT' with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨hQ, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hQ, h⟩))
  rcases hspec with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨hPcase _ a.symm (hmem _), hQcase _ b.symm (hmem _)⟩
  · exact ⟨hQcase _ b.symm (hmem _), hPcase _ a.symm (hmem _)⟩

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.corner_tile_edges_on_sides
