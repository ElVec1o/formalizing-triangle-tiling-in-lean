import Mathlib
import Erdos634.Draft.Wk22Z41Real
import Erdos634.Draft.L1990Thm1C

/-!
# Wk22Z41Tiles: Beeson-Zhang Lemma 4.1 for TILES (the perfect pairing of the c-internal tiles) (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 4.1), Zhang, Beeson-Rosu, Laczkovich.  Row: Z-L4.1 (continues `Wk22Z41Real.lemma41_edges`).

`Wk22Z41Real.lemma41_edges` pairs the c-EDGES.  Here every tile has exactly one edge of length `c` (the model's side lengths are `a, b, c` with `c` different from `a` and `b`),
so the pairing of c-edges is a pairing of tiles:
* `tile_c_edge_unique`: two edges of one tile of length `c` are the same edge.
* `lemma41_tiles`: there is `tau : Fin N -> Fin N` such that for every tile `i` with an interior c-edge `(i,k)`: `tau i` has an interior c-edge `(tau i, k')` on the same
  maximal segment with the opposite direction (so the two tiles lie on opposite sides of that line), `tau (tau i) = i` and `tau i != i`.
Same hypotheses as the edge form (`a/b` rational, `c/a` irrational for the model side lengths `a,b,c = sideLen D 0,1,2`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.BeesonRF23 Erdos634.Draft.Wk22Z41Real

namespace Erdos634.Draft.Wk22Z41Tiles

variable {N : ℕ}

theorem three_unique (x y z c s0 s1 : ℝ) (h : ({x, y, z} : Multiset ℝ) = {s0, c, s1}) (hca : c ≠ s0) (hcb : c ≠ s1) :
    (x = c → y = c → False) ∧ (x = c → z = c → False) ∧ (y = c → z = c → False) := by
  have hc := congrArg (Multiset.count c) h
  simp [Multiset.count_cons, hca, hcb] at hc
  refine ⟨fun hx hy => ?_, fun hx hz => ?_, fun hy hz => ?_⟩
  · subst hx; subst hy; simp at hc; try (split_ifs at hc <;> omega)
  · subst hx; subst hz; simp at hc; try (split_ifs at hc <;> omega)
  · subst hy; subst hz; simp at hc; try (split_ifs at hc <;> omega)

theorem tile_c_edge_unique (D : CongruentDissection N) (hab : ∃ q : ℚ, sideLen D 0 / sideLen D 1 = q)
    (hc : ¬ ∃ q : ℚ, sideLen D 2 / sideLen D 0 = q) (i : Fin N) (k k' : Fin 3)
    (hk : D.toDissection.eLen (i, k) = sideLen D 2) (hk' : D.toDissection.eLen (i, k') = sideLen D 2) : k = k' := by
  obtain ⟨hca, hcb⟩ := c_ne D hab hc
  have hm := (D.tiles_congruent i).sideMultiset_eq
  have hm' : ({D.toDissection.eLen (i, 0), D.toDissection.eLen (i, 2), D.toDissection.eLen (i, 1)} : Multiset ℝ)
      = {sideLen D 0, sideLen D 2, sideLen D 1} := hm
  obtain ⟨u1, u2, u3⟩ := three_unique _ _ _ _ _ _ hm' hca hcb
  by_contra hne
  fin_cases k <;> fin_cases k' <;> first
    | exact hne rfl
    | exact u1 hk hk'
    | exact u1 hk' hk
    | exact u2 hk hk'
    | exact u2 hk' hk
    | exact u3 hk hk'
    | exact u3 hk' hk

/-- **Beeson-Zhang Lemma 4.1, tile form, for a real congruent dissection.** -/
theorem lemma41_tiles (D : CongruentDissection N) (hab : ∃ q : ℚ, sideLen D 0 / sideLen D 1 = q)
    (hc : ¬ ∃ q : ℚ, sideLen D 2 / sideLen D 0 = q) :
    ∃ τ : Fin N → Fin N, ∀ i k, (i, k) ∈ D.toDissection.intEdges → D.toDissection.eLen (i, k) = sideLen D 2 →
      (∃ k', (τ i, k') ∈ D.toDissection.intEdges ∧ D.toDissection.eLen (τ i, k') = sideLen D 2 ∧
        msOf D.toDissection (τ i, k') = msOf D.toDissection (i, k) ∧
        D.toDissection.eDir (τ i, k') = Dir.neg (D.toDissection.eDir (i, k))) ∧ τ (τ i) = i ∧ τ i ≠ i := by
  obtain ⟨σ, hσ⟩ := lemma41_edges D hab hc
  let P : Fin N → Prop := fun i => ∃ k, ∃ h : (i, k) ∈ D.toDissection.intEdges, D.toDissection.eLen (i, k) = sideLen D 2
  let chosen : ∀ i, P i → {e : Fin N × Fin 3 // e ∈ D.toDissection.intEdges} :=
    fun i h => ⟨(i, Classical.choose h), Classical.choose (Classical.choose_spec h)⟩
  let τ : Fin N → Fin N := fun i => if h : P i then (σ (chosen i h)).1.1 else i
  have key : ∀ i k (hint : (i, k) ∈ D.toDissection.intEdges) (hl : D.toDissection.eLen (i, k) = sideLen D 2) (h : P i),
      chosen i h = ⟨(i, k), hint⟩ := by
    intro i k hint hl h
    have hk0 := Classical.choose_spec (Classical.choose_spec h)
    have hck : Classical.choose h = k := tile_c_edge_unique D hab hc i _ _ hk0 hl
    apply Subtype.ext
    show (i, Classical.choose h) = (i, k)
    rw [hck]
  have hτ : ∀ i k (hint : (i, k) ∈ D.toDissection.intEdges) (hl : D.toDissection.eLen (i, k) = sideLen D 2),
      τ i = (σ ⟨(i, k), hint⟩).1.1 := by
    intro i k hint hl
    have hP : P i := ⟨k, hint, hl⟩
    show (if h : P i then (σ (chosen i h)).1.1 else i) = _
    rw [dif_pos hP, key i k hint hl hP]
  refine ⟨τ, fun i k hint hl => ?_⟩
  obtain ⟨hl2, hinv, hms, hdir⟩ := hσ ⟨(i, k), hint⟩ hl
  have hτi := hτ i k hint hl
  have hτ2 := hτ (σ ⟨(i, k), hint⟩).1.1 (σ ⟨(i, k), hint⟩).1.2 (σ ⟨(i, k), hint⟩).2 hl2
  refine ⟨⟨(σ ⟨(i, k), hint⟩).1.2, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hτi]; exact (σ ⟨(i, k), hint⟩).2
  · rw [hτi]; exact hl2
  · rw [hτi]; exact hms
  · rw [hτi]; exact hdir
  · rw [hτi, hτ2]
    exact congrArg (fun w => w.1.1) hinv
  · rw [hτi]
    intro heq
    have hk' : (σ ⟨(i, k), hint⟩).1.2 = k := by
      refine tile_c_edge_unique D hab hc i _ _ ?_ hl
      have : (σ ⟨(i, k), hint⟩).1 = (i, (σ ⟨(i, k), hint⟩).1.2) := Prod.ext heq rfl
      rw [← this]; exact hl2
    have hvu : σ ⟨(i, k), hint⟩ = ⟨(i, k), hint⟩ := by
      apply Subtype.ext
      have : (σ ⟨(i, k), hint⟩).1 = (i, (σ ⟨(i, k), hint⟩).1.2) := Prod.ext heq rfl
      rw [this, hk']
    rw [hvu] at hdir
    exact dir_neg_ne _ hdir.symm

/-! ## Witness: the hypotheses of `lemma41_edges` / `lemma41_tiles` are satisfiable -/

theorem dist_mkPt_sq' (a b c d : ℝ) :
    dist (Erdos634.CertCoord.mkPt a b) (Erdos634.CertCoord.mkPt c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs, Erdos634.CertCoord.mkPt]

theorem det_T0 : Erdos634.CertCoord.det3 0 0 1 0 1 1 ≠ 0 := by simp [Erdos634.CertCoord.det3]

/-- the right isosceles triangle with the right angle at vertex 1: sides `1, 1, sqrt 2`. -/
noncomputable def T0 : Tri := Erdos634.CertCoord.mkTri 0 0 1 0 1 1 det_T0

theorem T0_s0 : dist (T0.pts 0) (T0.pts 1) = 1 := by
  have h : dist (Erdos634.CertCoord.mkPt 0 0) (Erdos634.CertCoord.mkPt 1 0) ^ 2 = 1 ^ 2 := by
    rw [dist_mkPt_sq']; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp h

theorem T0_s1 : dist (T0.pts 1) (T0.pts 2) = 1 := by
  have h : dist (Erdos634.CertCoord.mkPt 1 0) (Erdos634.CertCoord.mkPt 1 1) ^ 2 = 1 ^ 2 := by
    rw [dist_mkPt_sq']; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp h

theorem T0_s2 : dist (T0.pts 2) (T0.pts 0) = Real.sqrt 2 := by
  have h : dist (Erdos634.CertCoord.mkPt 1 1) (Erdos634.CertCoord.mkPt 0 0) ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [dist_mkPt_sq', Real.sq_sqrt (by norm_num)]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp h

/-- **Witness**: the `K = 2` ladder of `T0` (4 tiles, model `T0`, sides `a = b = 1`, `c = sqrt 2`) satisfies the hypotheses. -/
theorem lemma41_witness : ∃ D : CongruentDissection (2 * 2), (∃ q : ℚ, sideLen D 0 / sideLen D 1 = q) ∧
    ¬ ∃ q : ℚ, sideLen D 2 / sideLen D 0 = q := by
  refine ⟨Erdos634.Laczkovich.L1990T1C.ladderCDT T0 2 (by norm_num), ?_, ?_⟩
  · have e0 : sideLen (Erdos634.Laczkovich.L1990T1C.ladderCDT T0 2 (by norm_num)) 0 = 1 := T0_s0
    have e1 : sideLen (Erdos634.Laczkovich.L1990T1C.ladderCDT T0 2 (by norm_num)) 1 = 1 := T0_s1
    exact ⟨1, by rw [e0, e1]; norm_num⟩
  · rintro ⟨q, hq⟩
    have e0 : sideLen (Erdos634.Laczkovich.L1990T1C.ladderCDT T0 2 (by norm_num)) 0 = 1 := T0_s0
    have e2 : sideLen (Erdos634.Laczkovich.L1990T1C.ladderCDT T0 2 (by norm_num)) 2 = Real.sqrt 2 := T0_s2
    rw [e0, e2] at hq
    exact irrational_sqrt_two ⟨q, by rw [← hq]; simp⟩

end Erdos634.Draft.Wk22Z41Tiles

#print axioms Erdos634.Draft.Wk22Z41Tiles.tile_c_edge_unique
#print axioms Erdos634.Draft.Wk22Z41Tiles.lemma41_tiles
#print axioms Erdos634.Draft.Wk22Z41Tiles.lemma41_witness
