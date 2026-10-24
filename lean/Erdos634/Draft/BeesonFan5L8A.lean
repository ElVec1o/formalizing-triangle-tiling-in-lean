import Erdos634.Draft.BeesonFan3L7

/-!
# VertexFan 5, part 7: Beeson (1206.2229 v4) Lemma 8, fact (A) and (B) along the side `AC`, real tiling

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8, facts (A), (B)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed (A): if one tile (Tile 1) has a `c` edge `PQ` on the side `AC` and every other tile with an edge on `AC` has its `a` or `b` edge
there, then (no tile has its `gamma` angle at a vertex of `ABC`, hypothesis (iii)) Tile 0, the tile on `AC` immediately west of `P`,
has its `gamma` angle at `P`, and Tile 3, immediately east of `Q`, has its `gamma` angle at `Q`.  Printed (B): no other tile has its
`gamma` angle at `P`.  Proof as printed: the pigeonhole on the sub-chain `AP` (`QC`).

`l8_factA` takes the ordered chain `WallEndpoints.chain_endpoints` of side `k` (as `l7_side`), locates Tile 1 in it, and runs the
pigeonhole on the prefix and the suffix.  `W`, `Ea` are the west and east endpoints of Tile 1's edge in the direction `pts k -> pts (k+1)`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.TilePlacement Erdos634.Placement
  Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.BeesonFan3 Erdos634.SideWalk

namespace Erdos634.BeesonFan5

/-- Pigeonhole on an interval of chain positions. -/
theorem interval_pigeonhole (a b : ℕ) (hab : a < b) (e : ℕ → ℕ)
    (hrange : ∀ t, a ≤ t → t < b → e t = t ∨ e t = t + 1)
    (hinj : ∀ t t', a ≤ t → t < b → a ≤ t' → t' < b → t ≠ t' → e t = e t' → e t = a ∨ e t = b) :
    ∃ t, a ≤ t ∧ t < b ∧ (e t = a ∨ e t = b) := by
  by_contra hcon
  push Not at hcon
  have hmaps : ∀ t ∈ Finset.Ico a b, e t ∈ Finset.Icc (a + 1) (b - 1) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have h1 := hcon t ht.1 ht.2
    have h2 := hrange t ht.1 ht.2
    simp only [Finset.mem_Icc]
    omega
  have hinjOn : Set.InjOn e (Finset.Ico a b : Set ℕ) := by
    intro t ht t' ht' h
    rw [Finset.mem_coe, Finset.mem_Ico] at ht ht'
    by_contra hne
    have := hinj t t' ht.1 ht.2 ht'.1 ht'.2 hne h
    have h1 := hcon t ht.1 ht.2
    omega
  have hcard := Finset.card_le_card_of_injOn e hmaps hinjOn
  simp at hcard
  omega

theorem l8_factA {N : ℕ} (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3)
    (hγ : Real.pi / 2 < mA D 2)
    (i₁ : Fin N) (j₁ : Fin 3) (h1 : wallFun D.target k ((D.tile i₁).pts j₁) = 0)
    (h1' : wallFun D.target k ((D.tile i₁).pts (j₁ + 1)) = 0)
    (honly : ∀ i : Fin N, ∀ j : Fin 3, wallFun D.target k ((D.tile i).pts j) = 0 →
      wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = j₁)
    (hA : ∀ i : Fin N, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hC : ∀ i : Fin N, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2) :
    ∃ W Ea : Plane, ((W = (D.tile i₁).pts j₁ ∧ Ea = (D.tile i₁).pts (j₁ + 1)) ∨
        (W = (D.tile i₁).pts (j₁ + 1) ∧ Ea = (D.tile i₁).pts j₁)) ∧
      (W ≠ D.target.pts k → ∃ (i₀ : Fin N) (j₀ : Fin 3), i₀ ≠ i₁ ∧
        wallFun D.target k ((D.tile i₀).pts j₀) = 0 ∧ wallFun D.target k ((D.tile i₀).pts (j₀ + 1)) = 0 ∧
        ((D.tile i₀).pts j₀ = W ∨ (D.tile i₀).pts (j₀ + 1) = W) ∧ (D.tile i₀).localAngle W = mA D 2 ∧
        ∀ i : Fin N, (D.tile i).localAngle W = mA D 2 → i = i₀) ∧
      (Ea ≠ D.target.pts (k + 1) → ∃ (i₀ : Fin N) (j₀ : Fin 3), i₀ ≠ i₁ ∧
        wallFun D.target k ((D.tile i₀).pts j₀) = 0 ∧ wallFun D.target k ((D.tile i₀).pts (j₀ + 1)) = 0 ∧
        ((D.tile i₀).pts j₀ = Ea ∨ (D.tile i₀).pts (j₀ + 1) = Ea) ∧ (D.tile i₀).localAngle Ea = mA D 2 ∧
        ∀ i : Fin N, (D.tile i).localAngle Ea = mA D 2 → i = i₀) := by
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
  have hmem1 : (i₁, j₁) ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0 :=
    (Erdos634.BaseChain.mem_wallList D.toDissection _ _ _).mpr ⟨h1, h1'⟩
  obtain ⟨m, hmn, hEm⟩ := hsurj _ hmem1
  have hmuniq : ∀ t : Fin n, dist ((D.tile (E t.val).1).pts (E t.val).2) ((D.tile (E t.val).1).pts ((E t.val).2 + 1))
      = dist (D.model.pts 0) (D.model.pts 1) → t.val = m := by
    intro t hc
    obtain ⟨h0, h1⟩ := hWE t.val t.isLt
    have := honly _ _ h0 h1 hc
    apply hinj t.val m t.isLt hmn
    rw [hEm]; exact Prod.ext this.1 this.2
  have hang : ∀ t : Fin n, t.val ≠ m → (D.tile (E t.val).1).localAngle (edgeWest D.toDissection dir (E t.val)) = mA D 2 ∨
      (D.tile (E t.val).1).localAngle (edgeEast D.toDissection dir (E t.val)) = mA D 2 := by
    intro t ht
    obtain ⟨h0, h1⟩ := hWE t.val t.isLt
    have hg := gamma_end D (E t.val).1 (E t.val).2 (fun hc => ht (hmuniq t hc))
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
  have hg : ∀ t : Fin n, t.val ≠ m → ∃ q : Fin (n + 1), q.val = e t ∧ (D.tile (τ t)).localAngle (p q) = mA D 2 := by
    intro t ht
    by_cases hw : (D.tile (E t.val).1).localAngle (edgeWest D.toDissection dir (E t.val)) = mA D 2
    · refine ⟨⟨t.val, by omega⟩, ?_, ?_⟩
      · simp [e, hw]
      · show (D.tile (E t.val).1).localAngle (p ⟨t.val, _⟩) = _
        rw [hpW t]; exact hw
    · have he := (hang t ht).resolve_left hw
      refine ⟨⟨t.val + 1, by omega⟩, ?_, ?_⟩
      · simp [e, hw]
      · show (D.tile (E t.val).1).localAngle (p ⟨t.val + 1, _⟩) = _
        rw [hpE t]; exact he

  let e' : ℕ → ℕ := fun t => if ht : t < n then e ⟨t, ht⟩ else 0
  have he' : ∀ tf : Fin n, e' tf.val = e tf := by intro tf; simp [e', tf.isLt]
  have pig : ∀ a b : ℕ, a < b → b ≤ n → (∀ t, a ≤ t → t < b → t ≠ m) →
      ∃ t, a ≤ t ∧ t < b ∧ (e' t = a ∨ e' t = b) := by
    intro a b hab hbn hnm
    refine interval_pigeonhole a b hab e' ?_ ?_
    · intro t ht1 ht2
      have := hrange ⟨t, by omega⟩
      rw [he' ⟨t, by omega⟩]; exact this
    · intro t t' h1 h2 h3 h4 hne he
      by_contra hcon
      push Not at hcon
      have htn : t < n := by omega
      have htn' : t' < n := by omega
      have hr : e ⟨t, htn⟩ = t ∨ e ⟨t, htn⟩ = t + 1 := hrange ⟨t, htn⟩
      have hq : e' t = e ⟨t, htn⟩ := he' ⟨t, htn⟩
      have hq' : e' t' = e ⟨t', htn'⟩ := he' ⟨t', htn'⟩
      obtain ⟨q1, hq1, hang1⟩ := hg ⟨t, htn⟩ (hnm t h1 h2)
      obtain ⟨q2, hq2, hang2⟩ := hg ⟨t', htn'⟩ (hnm t' h3 h4)
      have hqq : q1 = q2 := Fin.ext (by omega)
      subst hqq
      have hlo : 0 < q1.val := by omega
      have hhi : q1.val < n := by omega
      obtain ⟨hf, hv⟩ := hint q1 hlo hhi
      have hne' : (⟨t, htn⟩ : Fin n) ≠ ⟨t', htn'⟩ := fun h => hne (Fin.mk.inj h)
      exact Erdos634.BeesonMap22b.at_most_one_obtuse D.toDissection hf hv (hτ.ne hne')
        (by rw [hang1]; exact hγ) (by rw [hang2]; exact hγ)
  have hEi : (E m).1 = i₁ := by rw [hEm]
  have hEj : (E m).2 = j₁ := by rw [hEm]
  have hwe := west_east D.toDissection dir (E m)
  have hpWm := hpW ⟨m, hmn⟩
  have hpEm := hpE ⟨m, hmn⟩
  refine ⟨edgeWest D.toDissection dir (E m), edgeEast D.toDissection dir (E m), ?_, ?_, ?_⟩
  · rcases hwe with ⟨w, e2⟩ | ⟨w, e2⟩
    · rw [hEi, hEj] at w e2; left; exact ⟨w, e2⟩
    · rw [hEi, hEj] at w e2; right; exact ⟨w, e2⟩
  · intro hW
    have hm0 : m ≠ 0 := by
      intro h0; apply hW; rw [h0]; exact hwest0
    obtain ⟨t, ht0, htm, ht⟩ := pig 0 m (by omega) (by omega) (fun t _ h => by omega)
    have htn : t < n := by omega
    obtain ⟨q1, hq1, hang1⟩ := hg ⟨t, htn⟩ (by show t ≠ m; omega)
    have hq : e' t = e ⟨t, htn⟩ := he' ⟨t, htn⟩
    have hr : e ⟨t, htn⟩ = t ∨ e ⟨t, htn⟩ = t + 1 := hrange ⟨t, htn⟩
    rcases ht with h0 | hmm
    · exfalso
      have hq0 : q1.val = 0 := by omega
      have : p q1 = D.target.pts k := by
        show (if q1.val = 0 then D.target.pts k else edgeEast D.toDissection dir (E (q1.val - 1))) = _
        rw [if_pos hq0]
      exact hA (E t).1 (by rw [← this]; exact hang1)
    · have htm1 : t + 1 = m := by omega
      have hq1m : q1 = ⟨m, by omega⟩ := Fin.ext (by show q1.val = m; omega)
      have hpq1 : p q1 = edgeWest D.toDissection dir (E m) := by rw [hq1m]; exact hpWm
      have hjm := hjunc t (by omega)
      rw [htm1] at hjm
      obtain ⟨hw0, hw1⟩ := hWE t htn
      refine ⟨(E t).1, (E t).2, ?_, hw0, hw1, ?_, ?_, ?_⟩
      · intro hi
        have : (⟨t, htn⟩ : Fin n) = ⟨m, hmn⟩ := by
          apply hτ
          show (E t).1 = (E m).1
          rw [hi, hEi]
        exact absurd (Fin.mk.inj this) (by omega)
      · rcases west_east D.toDissection dir (E t) with ⟨-, e3⟩ | ⟨-, e3⟩
        · right; exact e3.symm.trans hjm
        · left; exact e3.symm.trans hjm
      · rw [← hpq1]; exact hang1
      · intro i hi
        by_contra hne
        have hmid := hint ⟨m, by omega⟩ (by show 0 < m; omega) (by show m < n; omega)
        rw [hpWm] at hmid
        exact Erdos634.BeesonMap22b.at_most_one_obtuse D.toDissection hmid.1 hmid.2 hne
          (by rw [hi]; exact hγ) (by rw [← hpq1, hang1]; exact hγ)
  · intro hEa
    have hm1 : m + 1 < n := by
      by_contra h
      have hmn1 : m = n - 1 := by omega
      apply hEa; rw [hmn1]; exact heastlast
    obtain ⟨t, ht0, htn, ht⟩ := pig (m + 1) n (by omega) le_rfl (fun t h _ => by omega)
    obtain ⟨q1, hq1, hang1⟩ := hg ⟨t, htn⟩ (by show t ≠ m; omega)
    have hq : e' t = e ⟨t, htn⟩ := he' ⟨t, htn⟩
    have hr : e ⟨t, htn⟩ = t ∨ e ⟨t, htn⟩ = t + 1 := hrange ⟨t, htn⟩
    rcases ht with h0 | hnn
    · have htm1 : t = m + 1 := by omega
      have hq1m : q1 = ⟨m + 1, by omega⟩ := Fin.ext (by show q1.val = m + 1; omega)
      have hpq1 : p q1 = edgeEast D.toDissection dir (E m) := by rw [hq1m]; exact hpEm
      have hjm := hjunc m hm1
      obtain ⟨hw0, hw1⟩ := hWE t htn
      refine ⟨(E t).1, (E t).2, ?_, hw0, hw1, ?_, ?_, ?_⟩
      · intro hi
        have : (⟨t, htn⟩ : Fin n) = ⟨m, hmn⟩ := by
          apply hτ
          show (E t).1 = (E m).1
          rw [hi, hEi]
        exact absurd (Fin.mk.inj this) (by omega)
      · rcases west_east D.toDissection dir (E t) with ⟨e3, -⟩ | ⟨e3, -⟩
        · left; rw [← e3, htm1]; exact hjm.symm
        · right; rw [← e3, htm1]; exact hjm.symm
      · rw [← hpq1]; exact hang1
      · intro i hi
        by_contra hne
        have hmid := hint ⟨m + 1, by omega⟩ (by show 0 < m + 1; omega) (by show m + 1 < n; omega)
        have hpe : p ⟨m + 1, by omega⟩ = edgeEast D.toDissection dir (E m) := hpEm
        rw [hpe] at hmid
        exact Erdos634.BeesonMap22b.at_most_one_obtuse D.toDissection hmid.1 hmid.2 hne
          (by rw [hi]; exact hγ) (by rw [← hpq1, hang1]; exact hγ)
    · exfalso
      have hq0 : q1.val = n := by omega
      have : p q1 = D.target.pts (k + 1) := by
        show (if q1.val = 0 then D.target.pts k else edgeEast D.toDissection dir (E (q1.val - 1))) = _
        rw [if_neg (by omega), hq0]; exact heastlast
      exact hC (E t).1 (by rw [← this]; exact hang1)

end Erdos634.BeesonFan5

#print axioms Erdos634.BeesonFan5.l8_factA
