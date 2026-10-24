import Erdos634.Draft.BeesonMap22b
import Erdos634.BaseWalkGeneral

/-!
# VertexFan 3, part 3: Beeson (1206.2229 v4) Lemma 7, the chain of tiles along a side is a THEOREM

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 7), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonMap22b.l7_real` took as hypotheses a chain `p 0, ..., p n` of vertices along a side `PQ`, injective tile labels `tau`, and the fact
that each tile has its `gamma` angle at an end of its edge on `PQ` (`hrange`, `hg`).  Here they are produced for the side `k` of the
target of a real `CongruentDissection`:
* `gamma_end`: if a tile edge is not the side opposite the vertex of angle `mA D 2` (the `c` side in the convention `gamma = mA D 2`,
  `c = dist (model 0) (model 1)`), the tile has its `mA D 2` angle at an endpoint of that edge (one isometry `sigma`, no choice of two).
* `l7_side`: the wall chain `WallEndpoints.chain_endpoints` (instantiated with `wallFun`, `dirFun` as in `BaseWalkGeneral`) gives
  `p`, `tau` (injective: a triangle has at most one edge on a line, `hthird_general`) and `e`; `l7_real` then gives a tile with
  `gamma` at `P = pts k` or `Q = pts (k+1)`.
Hypotheses of `l7_side` (the printed ones): `gamma > pi/2`, and no tile edge on the side has length `c`.  Printed Lemma 7 says "no `c`
side on `PQ`" in exactly this sense.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.TilePlacement Erdos634.Placement
  Erdos634.OrientBridge Erdos634.ChainInstance

namespace Erdos634.BeesonFan3

theorem cong_data {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3), (∀ u v, dist (T.pts u) (T.pts v) = dist (U.pts (σ u)) (U.pts (σ v))) ∧
      (∀ k m j : Fin 3, EuclideanGeometry.angle (T.pts m) (T.pts k) (T.pts j) =
        EuclideanGeometry.angle (U.pts (σ m)) (U.pts (σ k)) (U.pts (σ j))) := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨σ, fun u v => ?_, fun k m j => ?_⟩
  · rw [← hf u, ← hf v]; exact (f.dist_eq _ _).symm
  · rw [← hf m, ← hf k, ← hf j]
    rw [show (f : Plane → Plane) = f.toRealAffineIsometryEquiv from
      (IsometryEquiv.coeFn_toRealAffineIsometryEquiv f).symm]
    exact (f.toRealAffineIsometryEquiv.toAffineIsometry.angle_map _ _ _).symm

theorem mA_two {N : ℕ} (D : CongruentDissection N) :
    mA D 2 = EuclideanGeometry.angle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) := rfl

/-- A tile edge that is not the `c` side has the tile's `mA D 2` angle at one of its endpoints. -/
theorem gamma_end {N : ℕ} (D : CongruentDissection N) (i : Fin N) (k : Fin 3)
    (hne : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) ≠ dist (D.model.pts 0) (D.model.pts 1)) :
    (D.tile i).localAngle ((D.tile i).pts k) = mA D 2 ∨
      (D.tile i).localAngle ((D.tile i).pts (k + 1)) = mA D 2 := by
  obtain ⟨σ, hd, ha⟩ := cong_data (D.tiles_congruent i)
  have hfin : ∀ k v : Fin 3, v = k ∨ v = k + 1 ∨ v = k + 2 := by decide
  have hne3 : ∀ x : Fin 3, x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 1 ≠ x + 2 := by decide
  have hp : ∀ x y : Fin 3, x ≠ 2 → y ≠ 2 → x ≠ y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by decide
  have key : ∀ j : Fin 3, σ j = 2 → (D.tile i).localAngle ((D.tile i).pts j) = mA D 2 := by
    intro j hj
    rw [Tri.localAngle_vertex]
    show EuclideanGeometry.angle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = _
    rw [ha j (j + 1) (j + 2), hj, mA_two]
    have h1 : σ (j + 1) ≠ 2 := fun h => (hne3 j).1 (σ.injective (h.trans hj.symm))
    have h2 : σ (j + 2) ≠ 2 := fun h => (hne3 j).2.1 (σ.injective (h.trans hj.symm))
    have h12 : σ (j + 1) ≠ σ (j + 2) := fun h => (hne3 j).2.2 (σ.injective h)
    rcases hp _ _ h1 h2 h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2]; exact EuclideanGeometry.angle_comm _ _ _
  rcases hfin k (σ.symm 2) with hv | hv | hv
  · left; exact key k (by rw [← hv]; simp)
  · right; exact key (k + 1) (by rw [← hv]; simp)
  · exfalso
    have h2 : σ (k + 2) = 2 := by rw [← hv]; simp
    have h0 : σ k ≠ 2 := fun h => (hne3 k).2.1 (σ.injective (h2.trans h.symm))
    have h1 : σ (k + 1) ≠ 2 := fun h => (hne3 k).2.2 (σ.injective (h.trans h2.symm))
    have h01 : σ k ≠ σ (k + 1) := fun h => (hne3 k).1 (σ.injective h).symm
    apply hne
    rw [hd]
    rcases hp _ _ h0 h1 h01 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2]; exact dist_comm _ _

theorem west_east {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ) (e : Fin N × Fin 3) :
    (edgeWest D dir e = (D.tile e.1).pts e.2 ∧ edgeEast D dir e = (D.tile e.1).pts (e.2 + 1)) ∨
      (edgeWest D dir e = (D.tile e.1).pts (e.2 + 1) ∧ edgeEast D dir e = (D.tile e.1).pts e.2) := by
  classical
  unfold edgeWest edgeEast
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩


open Erdos634.SideWalk

theorem hdirab_side (T : Tri) (k : Fin 3) :
    (dirFun T k).linear (T.pts k) ≤ (dirFun T k).linear (T.pts (k + 1)) := by
  have h1 : (dirFun T k).linear (T.pts (k + 1) -ᵥ T.pts k) =
      dirFun T k (T.pts (k + 1)) -ᵥ dirFun T k (T.pts k) := AffineMap.linearMap_vsub _ _ _
  have h2 : (dirFun T k).linear (T.pts (k + 1) -ᵥ T.pts k) =
      (dirFun T k).linear (T.pts (k + 1)) - (dirFun T k).linear (T.pts k) := by
    rw [vsub_eq_sub]; exact map_sub _ _ _
  have hbT : ∀ m : Fin 3, (T.basis : Fin 3 → Plane) m = T.pts m := fun m => rfl
  have c1 : T.basis.coord (k + 1) (T.pts (k + 1)) = 1 := by rw [← hbT, AffineBasis.coord_apply_eq]
  have c0 : T.basis.coord (k + 1) (T.pts k) = 0 := by
    rw [← hbT, AffineBasis.coord_apply_ne]; fin_cases k <;> decide
  have d1 : dirFun T k (T.pts (k + 1)) = sideOpp T (k + 2) := by
    show sideOpp T (k + 2) * T.basis.coord (k + 1) (T.pts (k + 1)) = _
    rw [c1]; ring
  have d0 : dirFun T k (T.pts k) = 0 := by
    show sideOpp T (k + 2) * T.basis.coord (k + 1) (T.pts k) = 0
    rw [c0]; ring
  have hs : 0 ≤ sideOpp T (k + 2) := dist_nonneg
  rw [d1, d0] at h1
  simp only [vsub_eq_sub] at h1 h2
  linarith

theorem two_edges_third (T : Tri) (g : Plane →ᵃ[ℝ] ℝ) (j j' : Fin 3) (hjj : j ≠ j')
    (a0 : g (T.pts j') = 0) (a1 : g (T.pts (j' + 1)) = 0) : g (T.pts (j + 2)) = 0 := by
  have hf : ∀ j j' : Fin 3, j ≠ j' → (j' = j + 1 ∨ j' = j + 2) := by decide
  have hf2 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
  rcases hf j j' hjj with rfl | rfl
  · rw [hf2] at a1; exact a1
  · exact a0

/-- **Beeson (1206.2229 v4) Lemma 7 on a real tiling.**  If `gamma = mA D 2 > pi/2` and no tile edge lying on side `k` of the target has
the length of the `c` side (`dist (model 0) (model 1)`), then some tile with an edge on the side has its `gamma` angle at `pts k` or
`pts (k+1)`. -/
theorem l7_side {N : ℕ} (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3)
    (hγ : Real.pi / 2 < mA D 2)
    (hnoc : ∀ i : Fin N, ∀ j : Fin 3, wallFun D.target k ((D.tile i).pts j) = 0 →
      wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) ≠ dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ (i : Fin N) (j : Fin 3), wallFun D.target k ((D.tile i).pts j) = 0 ∧
      wallFun D.target k ((D.tile i).pts (j + 1)) = 0 ∧
      ((D.tile i).localAngle (D.target.pts k) = mA D 2 ∨
        (D.tile i).localAngle (D.target.pts (k + 1)) = mA D 2) := by
  classical
  have hne : k ≠ k + 1 := by fin_cases k <;> decide
  have hab : D.target.pts k ≠ D.target.pts (k + 1) := pts_ne D.target hne
  have hthirdD : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0 :=
    hthird_general D.toDissection (wallFun D.target k) 0 (wallFun_linear_ne_zero D.target k)
      (fun y hy => by simpa using wallFun_le D.target k hy)
  have hdirab := hdirab_side D.target k
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, -⟩ :=
    Erdos634.WallEndpoints.chain_endpoints hN D.toDissection (wallFun D.target k) 0
      (dirFun D.target k).linear (hker_wallFun D.target k) (fun y hy => wallFun_le D.target k hy)
      (D.target.pts k) (D.target.pts (k + 1)) hab hdirab (edge_subset_frontier D.target k)
      (fun y hy => wallFun_eq_zero D.target k hy) (hface_wallFun D.target k) hthirdD
  set dir := (dirFun D.target k).linear with hdir
  have hWE : ∀ m, m < n → wallFun D.target k ((D.tile (E m).1).pts (E m).2) = 0 ∧
      wallFun D.target k ((D.tile (E m).1).pts ((E m).2 + 1)) = 0 :=
    fun m hm => (Erdos634.BaseChain.mem_wallList D.toDissection _ _ (E m)).mp (hmem m hm)
  have hend : ∀ m, m < n → ∀ x, (x = (D.tile (E m).1).pts (E m).2 ∨ x = (D.tile (E m).1).pts ((E m).2 + 1)) →
      x ∈ D.target.carrier ∧ wallFun D.target k x = 0 := by
    intro m hm x hx
    obtain ⟨h0, h1⟩ := hWE m hm
    rcases hx with rfl | rfl
    · exact ⟨tile_subset_target D.toDissection _ (subset_convexHull ℝ _ (Set.mem_range_self _)), h0⟩
    · exact ⟨tile_subset_target D.toDissection _ (subset_convexHull ℝ _ (Set.mem_range_self _)), h1⟩
  let p : Fin (n + 1) → Plane := fun q =>
    if q.val = 0 then D.target.pts k else edgeEast D.toDissection dir (E (q.val - 1))
  have hpW : ∀ t : Fin n, p ⟨t.val, by omega⟩ = edgeWest D.toDissection dir (E t.val) := by
    intro t
    show (if t.val = 0 then D.target.pts k else edgeEast D.toDissection dir (E (t.val - 1))) = _
    by_cases ht : t.val = 0
    · rw [if_pos ht, ht]; exact hwest0.symm
    · rw [if_neg ht]
      have := hjunc (t.val - 1) (by have := t.isLt; omega)
      rw [show t.val - 1 + 1 = t.val by omega] at this
      exact this
  have hpE : ∀ t : Fin n, p ⟨t.val + 1, by omega⟩ = edgeEast D.toDissection dir (E t.val) := by
    intro t
    show (if t.val + 1 = 0 then D.target.pts k else edgeEast D.toDissection dir (E (t.val + 1 - 1))) = _
    rw [if_neg (by omega)]; simp
  have hang : ∀ t : Fin n, (D.tile (E t.val).1).localAngle (edgeWest D.toDissection dir (E t.val)) = mA D 2 ∨
      (D.tile (E t.val).1).localAngle (edgeEast D.toDissection dir (E t.val)) = mA D 2 := by
    intro t
    obtain ⟨h0, h1⟩ := hWE t.val t.isLt
    have hg := gamma_end D (E t.val).1 (E t.val).2 (hnoc _ _ h0 h1)
    rcases west_east D.toDissection dir (E t.val) with ⟨w, e⟩ | ⟨w, e⟩
    · rw [w, e]; exact hg
    · rw [w, e]; exact hg.symm
  let τ : Fin n → Fin N := fun t => (E t.val).1
  have hτ : Function.Injective τ := by
    intro t t' h
    by_contra htt
    have hval : t.val ≠ t'.val := fun h' => htt (Fin.ext h')
    have hEne : (E t.val).2 ≠ (E t'.val).2 := by
      intro h2
      exact hval (hinj t.val t'.val t.isLt t'.isLt (Prod.ext h h2))
    obtain ⟨b0, b1⟩ := hWE t'.val t'.isLt
    have hth := hthirdD (E t.val) (hmem t.val t.isLt)
    have h' : (E t'.val).1 = (E t.val).1 := h.symm
    rw [h'] at b0 b1
    have := two_edges_third (D.tile (E t.val).1) (wallFun D.target k) (E t.val).2 (E t'.val).2 hEne b0 b1
    linarith
  have hint : ∀ q : Fin (n + 1), 0 < q.val → q.val < n →
      p q ∈ frontier D.target.carrier ∧ p q ∉ Set.range D.target.pts := by
    intro q hq0 hqn
    have hpq : p q = edgeWest D.toDissection dir (E q.val) := hpW ⟨q.val, hqn⟩
    have hpq' : p q = edgeEast D.toDissection dir (E (q.val - 1)) := by
      show (if q.val = 0 then D.target.pts k else edgeEast D.toDissection dir (E (q.val - 1))) = _
      rw [if_neg (by omega)]
    have hmem' : p q ∈ D.target.carrier ∧ wallFun D.target k (p q) = 0 := by
      rw [hpq]
      refine hend q.val hqn _ ?_
      rcases west_east D.toDissection dir (E q.val) with ⟨w, -⟩ | ⟨w, -⟩
      · exact Or.inl w
      · exact Or.inr w
    refine side_junction_frontier_nonvertex D.toDissection k dir hmem'.1 hmem'.2 ?_
    rw [min_eq_left hdirab, max_eq_right hdirab]
    constructor
    · rw [hpq, dir_edgeWest]; exact hlba q.val hq0 hqn
    · rw [hpq', dir_edgeEast]; exact hlbend (q.val - 1) (by omega)
  let e : Fin n → ℕ := fun t =>
    if (D.tile (E t.val).1).localAngle (edgeWest D.toDissection dir (E t.val)) = mA D 2 then t.val else t.val + 1
  have hrange : ∀ t : Fin n, e t = t ∨ e t = t + 1 := by
    intro t; simp only [e]; split_ifs <;> simp
  have hg : ∀ t : Fin n, ∃ q : Fin (n + 1), q.val = e t ∧ (D.tile (τ t)).localAngle (p q) = mA D 2 := by
    intro t
    by_cases hw : (D.tile (E t.val).1).localAngle (edgeWest D.toDissection dir (E t.val)) = mA D 2
    · refine ⟨⟨t.val, by omega⟩, ?_, ?_⟩
      · simp [e, hw]
      · show (D.tile (E t.val).1).localAngle (p ⟨t.val, _⟩) = _
        rw [hpW t]; exact hw
    · have he := (hang t).resolve_left hw
      refine ⟨⟨t.val + 1, by omega⟩, ?_, ?_⟩
      · simp [e, hw]
      · show (D.tile (E t.val).1).localAngle (p ⟨t.val + 1, _⟩) = _
        rw [hpE t]; exact he
  obtain ⟨t, q, hq, hqa⟩ := Erdos634.BeesonMap22b.l7_real hn0 D hγ p hint τ hτ e hrange hg
  refine ⟨(E t.val).1, (E t.val).2, (hWE t.val t.isLt).1, (hWE t.val t.isLt).2, ?_⟩
  rcases hq with hq0 | hqn
  · have : p q = D.target.pts k := by
      show (if q.val = 0 then D.target.pts k else edgeEast D.toDissection dir (E (q.val - 1))) = _
      rw [if_pos hq0]
    left; rw [← this]; exact hqa
  · have : p q = D.target.pts (k + 1) := by
      show (if q.val = 0 then D.target.pts k else edgeEast D.toDissection dir (E (q.val - 1))) = _
      rw [if_neg (by omega), hqn]; exact heastlast
    right; rw [← this]; exact hqa

end Erdos634.BeesonFan3

#print axioms Erdos634.BeesonFan3.gamma_end
#print axioms Erdos634.BeesonFan3.west_east
#print axioms Erdos634.BeesonFan3.l7_side
