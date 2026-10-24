import Erdos634.Draft.BeesonFan6Close

/-!
# VertexFan 6, part 2: the boundary walk on a side of the target and Beeson-Rosu Lemma 31, fact (A)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (2607.23453 v2, Lemma 31, fact (A); Beeson 1206.2229 v4, Lemma 7/8), Zhang, Laczkovich,
Paliy.  Formalization debt, not progress on the /goal outcomes.

`side_chain_data` repackages the construction inside `BeesonFan3.l7_side` (the sorted chain of tile edges on a side of the target,
`WallEndpoints.chain_endpoints`) as a reusable statement: the `n` tile edges on side `k` of a real `CongruentDissection` are listed as
`E 0, ..., E (n-1)`, consecutive ones share a vertex `p t`; `p 0, p n` are the corners of the side; the inner `p t` are boundary
non-corner points; every tile edge on the side occurs.

`fact_A_west` / `fact_A_east`: printed fact (A) of Lemma 31.  If the chain edge `E m` is the unique `c` edge on the side, none of the
tiles has its `gamma` angle at the corner `p 0` (resp. `p n`) (printed hypothesis (iii)), `gamma > pi/2`, and `m > 0` (resp. `m + 1 < n`),
then the tile of the edge `E (m-1)` (resp. `E (m+1)`), the tile "immediately west of `P`" (resp. east of `Q`), has its `gamma` angle at `P = p m`
(resp. `Q = p (m+1)`).  That is exactly the printed pigeon-hole: `m` tiles on `AP`, each with `gamma` at an end of its own edge, none at `A`,
at most one per point.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.TilePlacement Erdos634.Placement
  Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.BeesonFan3

namespace Erdos634.BeesonFan6

variable {N : ℕ}

theorem side_chain_data (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) :
    ∃ (n : ℕ) (E : Fin n → Fin N × Fin 3) (p : Fin (n + 1) → Plane), 0 < n ∧
      p 0 = D.target.pts k ∧ p (Fin.last n) = D.target.pts (k + 1) ∧
      (∀ t, wallFun D.target k ((D.tile (E t).1).pts (E t).2) = 0 ∧
        wallFun D.target k ((D.tile (E t).1).pts ((E t).2 + 1)) = 0) ∧
      (∀ t : Fin n, (((D.tile (E t).1).pts (E t).2 = p t.castSucc ∧ (D.tile (E t).1).pts ((E t).2 + 1) = p t.succ) ∨
        ((D.tile (E t).1).pts (E t).2 = p t.succ ∧ (D.tile (E t).1).pts ((E t).2 + 1) = p t.castSucc))) ∧
      (∀ t t' : Fin n, (E t).1 = (E t').1 → t = t') ∧
      (∀ i j, wallFun D.target k ((D.tile i).pts j) = 0 → wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
        ∃ t, E t = (i, j)) ∧
      (∀ q : Fin (n + 1), 0 < q.val → q.val < n →
        p q ∈ frontier D.target.carrier ∧ p q ∉ Set.range D.target.pts) ∧
      (∃ d : Plane →ₗ[ℝ] ℝ, StrictMono (fun q : Fin (n + 1) => d (p q)) ∧
        ∀ v, (wallFun D.target k).linear v = 0 → d v = 0 → v = 0) ∧
      (∀ t, wallFun D.target k ((D.tile (E t).1).pts ((E t).2 + 2)) < 0) := by
  classical
  have hne : k ≠ k + 1 := by fin_cases k <;> decide
  have hab : D.target.pts k ≠ D.target.pts (k + 1) := pts_ne D.target hne
  have hthirdD : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0 :=
    hthird_general D.toDissection (wallFun D.target k) 0 (wallFun_linear_ne_zero D.target k)
      (fun y hy => by simpa using wallFun_le D.target k hy)
  have hdirab := hdirab_side D.target k
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, hsurj⟩ :=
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
  refine ⟨n, fun t => E t.val, p, by omega, ?_, ?_, fun t => hWE t.val t.isLt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (if (0 : Fin (n + 1)).val = 0 then D.target.pts k else _) = _
    simp
  · show (if (Fin.last n).val = 0 then D.target.pts k else edgeEast D.toDissection dir (E ((Fin.last n).val - 1))) = _
    rw [if_neg (by simp; omega)]
    simp only [Fin.val_last]
    exact heastlast
  · intro t
    have a := hpW t
    have b := hpE t
    rcases west_east D.toDissection dir (E t.val) with ⟨w, e⟩ | ⟨w, e⟩
    · left; exact ⟨by rw [← w, ← a]; rfl, by rw [← e, ← b]; rfl⟩
    · right; exact ⟨by rw [← e, ← b]; rfl, by rw [← w, ← a]; rfl⟩
  · intro t t' h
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
  · intro i j hi hj
    have hx : (i, j) ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0 :=
      (Erdos634.BaseChain.mem_wallList D.toDissection _ _ (i, j)).mpr ⟨hi, hj⟩
    obtain ⟨t, ht, hEt⟩ := hsurj _ hx
    exact ⟨⟨t, ht⟩, hEt⟩
  · intro q hq0 hqn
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
  · refine ⟨dir, ?_, hker_wallFun D.target k⟩
    rw [Fin.strictMono_iff_lt_succ]
    intro t
    have h1 := hpW t
    have h2 := hpE t
    have h3 := hnondeg t.val t.isLt
    have e1 : p t.castSucc = edgeWest D.toDissection dir (E t.val) := h1
    have e2 : p t.succ = edgeEast D.toDissection dir (E t.val) := h2
    show dir (p t.castSucc) < dir (p t.succ)
    rw [e1, e2, dir_edgeWest, dir_edgeEast]
    exact h3
  · intro t
    exact hthirdD _ (hmem t.val t.isLt)

/-- the pigeonhole on a stretch of the side, from `l7_real`: `gamma` at an end of each tile's own edge. -/
theorem seg_pigeon (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2) {n' : ℕ} (hn' : 0 < n')
    (p : Fin (n' + 1) → Plane)
    (hint : ∀ q : Fin (n' + 1), 0 < q.val → q.val < n' →
      p q ∈ frontier D.target.carrier ∧ p q ∉ Set.range D.target.pts)
    (τ : Fin n' → Fin N) (hτ : Function.Injective τ)
    (hends : ∀ t : Fin n', (D.tile (τ t)).localAngle (p t.castSucc) = mA D 2 ∨
      (D.tile (τ t)).localAngle (p t.succ) = mA D 2) :
    ∃ (t : Fin n') (q : Fin (n' + 1)), (q.val = 0 ∨ q.val = n') ∧ (D.tile (τ t)).localAngle (p q) = mA D 2 := by
  classical
  let e : Fin n' → ℕ := fun t =>
    if (D.tile (τ t)).localAngle (p t.castSucc) = mA D 2 then t.val else t.val + 1
  refine Erdos634.BeesonMap22b.l7_real hn' D hγ p hint τ hτ e (fun t => by simp only [e]; split_ifs <;> simp) (fun t => ?_)
  by_cases hw : (D.tile (τ t)).localAngle (p t.castSucc) = mA D 2
  · exact ⟨t.castSucc, by simp [e, hw], hw⟩
  · exact ⟨t.succ, by simp [e, hw], (hends t).resolve_left hw⟩

/-- three points of a line `g = 0` strictly ordered by `d` (a coordinate along the line): the middle one is strictly between. -/
theorem sbtw_of_line (g : Plane →ᵃ[ℝ] ℝ) (d : Plane →ₗ[ℝ] ℝ)
    (hker : ∀ v, g.linear v = 0 → d v = 0 → v = 0) {A B C : Plane} (hA : g A = 0) (hB : g B = 0) (hC : g C = 0)
    (h1 : d A < d B) (h2 : d B < d C) : Sbtw ℝ A B C := by
  have hden : 0 < d C - d A := by linarith
  set s : ℝ := (d B - d A) / (d C - d A) with hs
  have hs0 : 0 < s := div_pos (by linarith) hden
  have hs1 : s < 1 := by rw [hs, div_lt_one hden]; linarith
  have hBeq : B = AffineMap.lineMap A C s := by
    have hv : B - AffineMap.lineMap A C s = 0 := by
      apply hker
      · have e1 : g.linear (B - AffineMap.lineMap A C s) = g B - g (AffineMap.lineMap A C s) := by
          rw [← vsub_eq_sub, AffineMap.linearMap_vsub]
          rfl
        have e2 : g (AffineMap.lineMap A C s) = (1 - s) * g A + s * g C := by
          rw [AffineMap.apply_lineMap]; simp [AffineMap.lineMap_apply]; ring
        rw [e1, e2, hA, hB, hC]; ring
      · have e : AffineMap.lineMap A C s = A + s • (C - A) := by
          rw [AffineMap.lineMap_apply]; simp [add_comm]
        rw [e, map_sub, map_add, map_smul, map_sub, smul_eq_mul, hs]
        field_simp
        ring
    exact sub_eq_zero.mp hv
  refine ⟨⟨s, ⟨hs0.le, hs1.le⟩, hBeq.symm⟩, ?_, ?_⟩
  · intro h
    rw [h] at h1; exact lt_irrefl _ h1
  · intro h
    rw [h] at h2; exact lt_irrefl _ h2

/-- **Printed fact (A) of Lemma 31, on a real tiling.**  Side `k` of the target; `gamma > pi/2`; no tile has its `gamma` angle at either
corner of the side (printed (iii)); `(i₁, k₁)` is the unique tile edge of length `c` on the side (Tile 1: the printed supposition "just one
tile with a `c` edge on `AC`").  Then at each endpoint `X` of Tile 1's edge that is not a corner of the side there is another tile with an
edge on the side ending at `X` and with its `gamma` angle at `X` (Tile 0 at `P`, Tile 3 at `Q`). -/
theorem fact_A (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2)
    (i₁ : Fin N) (k₁ : Fin 3)
    (h1 : wallFun D.target k ((D.tile i₁).pts k₁) = 0 ∧ wallFun D.target k ((D.tile i₁).pts (k₁ + 1)) = 0)
    (hone : ∀ i j, wallFun D.target k ((D.tile i).pts j) = 0 → wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = k₁)
    (hc1 : dist ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) = dist (D.model.pts 0) (D.model.pts 1))
    {X : Plane} (hX : X = (D.tile i₁).pts k₁ ∨ X = (D.tile i₁).pts (k₁ + 1))
    (hXA : X ≠ D.target.pts k) (hXC : X ≠ D.target.pts (k + 1)) :
    ∃ i j, i ≠ i₁ ∧ wallFun D.target k ((D.tile i).pts j) = 0 ∧ wallFun D.target k ((D.tile i).pts (j + 1)) = 0 ∧
      (X = (D.tile i).pts j ∨ X = (D.tile i).pts (j + 1)) ∧ (D.tile i).localAngle X = mA D 2 ∧
      (X ∈ frontier D.target.carrier ∧ X ∉ Set.range D.target.pts) ∧
      ∃ Q', (Q' = (D.tile i₁).pts k₁ ∨ Q' = (D.tile i₁).pts (k₁ + 1)) ∧ Q' ≠ X ∧
        ∀ P', (P' = (D.tile i).pts j ∨ P' = (D.tile i).pts (j + 1)) → P' ≠ X → Sbtw ℝ P' X Q' := by
  classical
  obtain ⟨n, E, p, hn0, hp0, hpn, hWE, hends, hτ, hsurj, hint, ⟨d, hd, hker⟩, hthird⟩ := side_chain_data hN D k
  have hlt : mA D 2 < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model 2
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ := hsurj i₁ k₁ h1.1 h1.2
  -- every other chain edge is not a `c` edge
  have hnotc : ∀ t : Fin n, t ≠ m →
      dist ((D.tile (E t).1).pts (E t).2) ((D.tile (E t).1).pts ((E t).2 + 1)) ≠ dist (D.model.pts 0) (D.model.pts 1) := by
    intro t htm hcc
    obtain ⟨hi, hj⟩ := hone _ _ (hWE t).1 (hWE t).2 hcc
    apply htm
    apply hτ
    exact hi.trans (by rw [hm])
  -- gamma at an end of each non-`c` chain edge, in terms of `p`
  have hge : ∀ t : Fin n, t ≠ m → (D.tile (E t).1).localAngle (p t.castSucc) = mA D 2 ∨
      (D.tile (E t).1).localAngle (p t.succ) = mA D 2 := by
    intro t htm
    have hg := gamma_end D (E t).1 (E t).2 (hnotc t htm)
    rcases hends t with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b] at hg; exact hg
    · rw [a, b] at hg; exact hg.symm
  -- a tile with `gamma` at a point of the side line has the point as an endpoint of its chain edge
  have hvert : ∀ (t : Fin n) (Y : Plane), wallFun D.target k Y = 0 → (D.tile (E t).1).localAngle Y = mA D 2 →
      Y = p t.castSucc ∨ Y = p t.succ := by
    intro t Y hY hang
    obtain ⟨m3, hm3⟩ := vertex_of_localAngle_corner (D.tile (E t).1) hang
      (by linarith) (by linarith) (by linarith)
    have hcases : ∀ j m3 : Fin 3, m3 = j ∨ m3 = j + 1 ∨ m3 = j + 2 := by decide
    rcases hcases (E t).2 m3 with h | h | h
    · subst h
      rcases hends t with ⟨a, -⟩ | ⟨a, -⟩
      · left; rw [← hm3, a]
      · right; rw [← hm3, a]
    · subst h
      rcases hends t with ⟨-, b⟩ | ⟨-, b⟩
      · right; rw [← hm3, b]
      · left; rw [← hm3, b]
    · exfalso
      have := hthird t
      rw [← h, hm3, hY] at this
      exact lt_irrefl _ this
  have hX' : X = p m.castSucc ∨ X = p m.succ := by
    have e0 : E m = (i₁, k₁) := hm
    rcases hends m with ⟨a, b⟩ | ⟨a, b⟩
    · rw [e0] at a b
      rcases hX with rfl | rfl
      · left; exact a
      · right; exact b
    · rw [e0] at a b
      rcases hX with rfl | rfl
      · right; exact a
      · left; exact b
  have hpinj : Function.Injective p := Function.Injective.of_comp hd.injective
  have hendw : ∀ t : Fin n, wallFun D.target k (p t.castSucc) = 0 ∧ wallFun D.target k (p t.succ) = 0 := by
    intro t
    rcases hends t with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨by rw [← a]; exact (hWE t).1, by rw [← b]; exact (hWE t).2⟩
    · exact ⟨by rw [← b]; exact (hWE t).2, by rw [← a]; exact (hWE t).1⟩
  have hpw : ∀ q : Fin (n + 1), wallFun D.target k (p q) = 0 := by
    intro q
    by_cases hq : q.val < n
    · have : q = Fin.castSucc ⟨q.val, hq⟩ := Fin.ext rfl
      rw [this]; exact (hendw _).1
    · have : q = Fin.succ ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact (hendw _).2
  have hsb : ∀ {a b c : Fin (n + 1)}, a < b → b < c → Sbtw ℝ (p a) (p b) (p c) := fun hab hbc =>
    sbtw_of_line (wallFun D.target k) d hker (hpw _) (hpw _) (hpw _) (hd hab) (hd hbc)
  have hmn := m.isLt
  rcases hX' with hXm | hXm
  · -- `X = P = p m`: the prefix `AP`
    have hm0 : 0 < m.val := by
      by_contra h0
      apply hXA
      have : m.castSucc = (0 : Fin (n + 1)) := Fin.ext (by simp; omega)
      rw [hXm, this, hp0]
    let p' : Fin (m.val + 1) → Plane := fun q => p ⟨q.val, by have := q.isLt; omega⟩
    let τ' : Fin m.val → Fin N := fun t => (E ⟨t.val, by omega⟩).1
    obtain ⟨t, q, hq, hqa⟩ := seg_pigeon D hγ hm0 p'
      (fun q hq0 hqm => hint ⟨q.val, by have := q.isLt; omega⟩ hq0 (by show q.val < n; omega))
      τ' (fun t t' h => by
        have := hτ _ _ h
        exact Fin.ext (by simpa using this))
      (fun t => hge ⟨t.val, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega))
    have htn : t.val < n := by have := t.isLt; omega
    rcases hq with hq | hq
    · exfalso
      have hq' : q = 0 := Fin.ext hq
      apply hnoA (τ' t)
      have : p' q = D.target.pts k := by rw [hq']; exact hp0
      rw [← this]; exact hqa
    · have hqe : p' q = X := by
        rw [hXm]; show p ⟨q.val, _⟩ = p m.castSucc
        congr 1; ext; simp [hq]
      rw [hqe] at hqa
      have hXwall : wallFun D.target k X = 0 := by
        rcases hX with h | h
        · rw [h]; exact h1.1
        · rw [h]; exact h1.2
      have ht := hvert ⟨t.val, htn⟩ X hXwall hqa
      have hmt : m.val = t.val + 1 := by
        rcases ht with h | h
        · have := hpinj (hXm.symm.trans h)
          have := congrArg Fin.val this
          simp at this
          have := t.isLt; omega
        · have := hpinj (hXm.symm.trans h)
          have := congrArg Fin.val this
          simpa using this
      refine ⟨(E ⟨t.val, htn⟩).1, (E ⟨t.val, htn⟩).2, ?_, (hWE _).1, (hWE _).2, ?_, hqa, ?_, ?_⟩
      · intro h
        have := hτ ⟨t.val, htn⟩ m (h.trans (by rw [hm]))
        have := congrArg Fin.val this
        simp at this; omega
      · rcases hends ⟨t.val, htn⟩ with ⟨a, b⟩ | ⟨a, b⟩
        · rcases ht with h | h
          · left; exact h.trans a.symm
          · right; exact h.trans b.symm
        · rcases ht with h | h
          · right; exact h.trans b.symm
          · left; exact h.trans a.symm
      · rw [hXm]; exact hint m.castSucc hm0 hmn
      · refine ⟨p m.succ, ?_, ?_, ?_⟩
        · rcases hends m with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [hm] at a b
          · right; exact b.symm
          · left; exact a.symm
        · intro h
          have := hpinj (h.trans hXm)
          have := congrArg Fin.val this
          simp at this
        · intro P' hP' hne
          rw [hXm] at hne ⊢
          have htm : (⟨t.val, htn⟩ : Fin n).succ = m.castSucc := Fin.ext (by simp; omega)
          have hlt : (⟨t.val, htn⟩ : Fin n).castSucc < m.castSucc := by
            show t.val < m.val; have := t.isLt; omega
          have hlt2 : m.castSucc < m.succ := by show m.val < m.val + 1; omega
          rcases hends ⟨t.val, htn⟩ with ⟨a, b⟩ | ⟨a, b⟩
          · rcases hP' with h | h
            · rw [h, a]; exact hsb hlt hlt2
            · exact absurd (by rw [h, b, htm]) hne
          · rcases hP' with h | h
            · exact absurd (by rw [h, a, htm]) hne
            · rw [h, b]; exact hsb hlt hlt2
  · -- `X = Q = p (m+1)`: the suffix `QC`
    have hmn' : m.val + 1 < n := by
      by_contra h0
      apply hXC
      have : m.succ = Fin.last n := Fin.ext (by simp; omega)
      rw [hXm, this]; exact hpn
    set n' := n - (m.val + 1) with hn'def
    have hn' : 0 < n' := by omega
    let p' : Fin (n' + 1) → Plane := fun q => p ⟨m.val + 1 + q.val, by have := q.isLt; omega⟩
    let τ' : Fin n' → Fin N := fun t => (E ⟨m.val + 1 + t.val, by have := t.isLt; omega⟩).1
    obtain ⟨t, q, hq, hqa⟩ := seg_pigeon D hγ hn' p'
      (fun q hq0 hqm => hint ⟨m.val + 1 + q.val, by have := q.isLt; omega⟩ (by show 0 < m.val + 1 + q.val; omega)
        (by show m.val + 1 + q.val < n; omega))
      τ' (fun t t' h => by
        have := hτ _ _ h
        exact Fin.ext (by have := congrArg Fin.val this; simpa using this))
      (fun t => hge ⟨m.val + 1 + t.val, by have := t.isLt; omega⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega))
    have htn : m.val + 1 + t.val < n := by have := t.isLt; omega
    rcases hq with hq | hq
    · have hq' : q = 0 := Fin.ext hq
      have hqe : p' q = X := by
        rw [hXm, hq']
        exact congrArg p (Fin.ext (by simp))
      rw [hqe] at hqa
      have hXwall : wallFun D.target k X = 0 := by
        rcases hX with h | h
        · rw [h]; exact h1.1
        · rw [h]; exact h1.2
      have ht := hvert ⟨m.val + 1 + t.val, htn⟩ X hXwall hqa
      have hmt : t.val = 0 := by
        rcases ht with h | h
        · have := hpinj (hXm.symm.trans h)
          have := congrArg Fin.val this
          simp at this; omega
        · have := hpinj (hXm.symm.trans h)
          have := congrArg Fin.val this
          simp at this; omega
      refine ⟨(E ⟨m.val + 1 + t.val, htn⟩).1, (E ⟨m.val + 1 + t.val, htn⟩).2, ?_, (hWE _).1, (hWE _).2, ?_, hqa, ?_, ?_⟩
      · intro h
        have := hτ ⟨m.val + 1 + t.val, htn⟩ m (h.trans (by rw [hm]))
        have := congrArg Fin.val this
        simp at this; omega
      · rcases hends ⟨m.val + 1 + t.val, htn⟩ with ⟨a, b⟩ | ⟨a, b⟩
        · rcases ht with h | h
          · left; exact h.trans a.symm
          · right; exact h.trans b.symm
        · rcases ht with h | h
          · right; exact h.trans b.symm
          · left; exact h.trans a.symm
      · rw [hXm]; exact hint m.succ (by simp) (by simp; omega)
      · refine ⟨p m.castSucc, ?_, ?_, ?_⟩
        · rcases hends m with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [hm] at a b
          · left; exact a.symm
          · right; exact b.symm
        · intro h
          have := hpinj (h.trans hXm)
          have := congrArg Fin.val this
          simp at this
        · intro P' hP' hne
          rw [hXm] at hne ⊢
          have hmt0 : t.val = 0 := hmt
          have htc : (⟨m.val + 1 + t.val, htn⟩ : Fin n).castSucc = m.succ := Fin.ext (by simp; omega)
          have hlt : m.castSucc < m.succ := by show m.val < m.val + 1; omega
          have hlt2 : m.succ < (⟨m.val + 1 + t.val, htn⟩ : Fin n).succ := by
            show m.val + 1 < m.val + 1 + t.val + 1; omega
          rcases hends ⟨m.val + 1 + t.val, htn⟩ with ⟨a, b⟩ | ⟨a, b⟩
          · rcases hP' with h | h
            · exact absurd (by rw [h, a, htc]) hne
            · rw [h, b]; exact (hsb hlt hlt2).symm
          · rcases hP' with h | h
            · rw [h, a]; exact (hsb hlt hlt2).symm
            · exact absurd (by rw [h, b, htc]) hne
    · exfalso
      apply hnoC (τ' t)
      have : p' q = D.target.pts (k + 1) := by
        have : q = Fin.last n' := Fin.ext (by simp; exact hq)
        rw [this]; show p ⟨m.val + 1 + n', _⟩ = _
        rw [← hpn]; congr 1; ext; simp; omega
      rw [← this]; exact hqa

end Erdos634.BeesonFan6

#print axioms Erdos634.BeesonFan6.side_chain_data
#print axioms Erdos634.BeesonFan6.fact_A
