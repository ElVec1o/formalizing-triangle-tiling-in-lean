import Erdos634.Draft.LaczFormalT6
import Erdos634.Draft.CaseALemmaHGlue
import Erdos634.Draft.Equilateral3
import Erdos634.CellCoord
import Erdos634.TP_hilbert
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Beeson, "Triangle tiling I: the tile is similar to the triangle" (arXiv 1206.2231), small items: Def 1, Lemmas 1, 3, 9, Corollary 1

NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.2231), Beeson-Rosu, Snover-Waiveris-Williams (reptile), Zhang, Laczkovich.  Formalization debt, not /goal progress.
No use of Beeson TT-V Thm 1 / Lemma 7.

* Def 1 (maximal segment): `IsMaxSegment`, `tilingEdges`, `MaxSegment`.
* Lemma 1: angle core `lemma1_core` (two corner angles at a boundary / non-strict interior vertex with a single interior edge sum to pi;
  then both are the largest angle and it equals pi/2).  The printed proof orders the angles (alpha <= beta <= gamma); stated with that ordering.
  NOT done: the passage from "only one interior edge at P" in a geometric tiling to "exactly two tile corners at P, summing to pi".
* Lemma 3 (i) `lemma3_degree`: `[Q(e^{2 m pi i / n}) : Q] = phi(n)` for coprime `m, n`; (ii) `phi n = 4 <-> n in {5,8,10,12}`, `phi n = 8 <-> n in {15,16,20,24,30}`.
  NOT done: the sub-claim "tan theta rational and sin theta irrational gives degree 4".
* Corollary 1 `corollary1`: `sin theta` or `cos theta` rational, `theta` a rational multiple of pi in `[0, pi)`: `theta` is a multiple of `2 pi / n` with `n` in `{4,5,8,10,12}`
  (in fact always `n = 12` works, which is stronger).
* Lemma 9: `lemma9_square` (T and ABC equilateral implies `N` square) via `reptile_SWW` (Snover-Waiveris-Williams; Beeson-Rosu Thm 5); witnesses for the hypotheses
  (`lemma9_witness`: the 4-tile subdivision of an equilateral triangle).  The printed second clause "and the tiling is a quadratic tiling" is NOT proved.
-/

open Real Erdos634.Geometry Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.REG6BOIS

/-! ## Definition 1 -/

/-- `S = [p, q]` is a maximal segment of the set `E` (a union of edges): non-degenerate, contained in `E`, and not contained in any strictly
longer segment contained in `E`. -/
def IsMaxSegment (E : Set Plane) (p q : Plane) : Prop :=
  p ≠ q ∧ segment ℝ p q ⊆ E ∧
    ∀ p' q' : Plane, segment ℝ p q ⊆ segment ℝ p' q' → segment ℝ p' q' ⊆ E → segment ℝ p' q' ⊆ segment ℝ p q

/-- The union of the edges of the tiles of a dissection. -/
def tilingEdges {N : ℕ} (D : CongruentDissection N) : Set Plane :=
  ⋃ (i : Fin N) (k : Fin 3), segment ℝ ((D.tile i).pts k) ((D.tile i).pts (k + 1))

/-- Beeson Def 1: a maximal segment in a tiling. -/
def MaxSegment {N : ℕ} (D : CongruentDissection N) (p q : Plane) : Prop := IsMaxSegment (tilingEdges D) p q

theorem isMaxSegment_self (p q : Plane) (h : p ≠ q) : IsMaxSegment (segment ℝ p q) p q :=
  ⟨h, subset_rfl, fun _ _ _ h2 => h2⟩

/-! ## Lemma 1 (angle core) -/

/-- Beeson Lemma 1, angle content.  `x ≤ y ≤ z` are the tile angles (positive, sum `π`); the two corner angles `a, b` at the vertex are tile angles and
sum to `π` (boundary or non-strict interior vertex with exactly two corners).  Then `a = b = z` and `z = π/2`. -/
theorem lemma1_core (x y z a b : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hsum : x + y + z = π)
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hab : a + b = π) :
    a = z ∧ b = z ∧ z = π / 2 := by
  have hz : a = z ∧ b = z := by
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | (exfalso; linarith) | exact ⟨rfl, rfl⟩
  refine ⟨hz.1, hz.2, ?_⟩
  rw [hz.1, hz.2] at hab; linarith

/-- Witness for the hypotheses of `lemma1_core`: the 30-60-90 angles `(π/6, π/3, π/2)` with `a = b = π/2`. -/
theorem lemma1_witness : ∃ x y z a b : ℝ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = π ∧ (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) ∧ a + b = π :=
  ⟨π / 6, π / 3, π / 2, π / 2, π / 2, by positivity, by linarith [pi_pos], by linarith [pi_pos], by ring,
    Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by ring⟩

/-! ## Lemma 3, Corollary 1 -/

/-- Beeson Lemma 3 (i): for coprime `m, n` (`n ≥ 1`), `e^{2π i m/n}` has degree `φ(n)` over `ℚ`. -/
theorem lemma3_degree (m n : ℕ) (hn : n ≠ 0) (hco : m.Coprime n) :
    (minpoly ℚ (Complex.exp (2 * π * Complex.I * (m / n)))).natDegree = n.totient := by
  have hp := Complex.isPrimitiveRoot_exp_of_coprime m n hn hco
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hp (Nat.pos_of_ne_zero hn), Polynomial.natDegree_cyclotomic]

/-- Beeson Lemma 3 (ii): `φ n = 4` exactly for `n = 5, 8, 10, 12`. -/
theorem totient_eq_four (n : ℕ) (hn : 0 < n) : n.totient = 4 ↔ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
  have hle : n.totient = 4 → n ≤ 30 := fun h => Erdos634.Geometry.CaseA.LemmaH.le_30 hn (by omega)
  constructor
  · intro h
    have := hle h
    interval_cases n <;> simp_all <;> revert h <;> decide
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Beeson Lemma 3 (ii): `φ n = 8` exactly for `n = 15, 16, 20, 24, 30`. -/
theorem totient_eq_eight (n : ℕ) (hn : 0 < n) : n.totient = 8 ↔ n = 15 ∨ n = 16 ∨ n = 20 ∨ n = 24 ∨ n = 30 := by
  have hle : n.totient = 8 → n ≤ 30 := fun h => Erdos634.Geometry.CaseA.LemmaH.le_30 hn (by omega)
  constructor
  · intro h
    have := hle h
    interval_cases n <;> simp_all <;> revert h <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Witness for Lemma 3's hypotheses: `θ = 2π·1/5` (`m = 1`, `n = 5`), degree `4`. -/
theorem lemma3_witness : (minpoly ℚ (Complex.exp (2 * π * Complex.I * ((1 : ℕ) / (5 : ℕ))))).natDegree = 4 := by
  rw [lemma3_degree 1 5 (by norm_num) (by norm_num)]; decide

/-- **Beeson Corollary 1.**  If `sin θ` or `cos θ` is rational and `θ ∈ [0, π)` is a rational multiple of `π`, then `θ` is a multiple of `2π/n` for
some `n ∈ {4,5,8,10,12}` (indeed `n = 12` always works). -/
theorem corollary1 (θ : ℝ) (hθ : ∃ r : ℚ, θ = r * π) (h0 : 0 ≤ θ) (h1 : θ < π)
    (hrat : (∃ q : ℚ, Real.sin θ = q) ∨ (∃ q : ℚ, Real.cos θ = q)) :
    ∃ n ∈ ({4, 5, 8, 10, 12} : Finset ℕ), ∃ k : ℕ, θ = k * (2 * π / n) := by
  refine ⟨12, by simp, ?_⟩
  have key : ∀ k : ℕ, θ = k * (π / 6) → ∃ k : ℕ, θ = k * (2 * π / (12 : ℕ)) := by
    intro k hk
    exact ⟨k, by rw [hk]; push_cast; ring⟩
  have hpi := pi_pos
  rcases hrat with hs | hc
  · have h := niven_sin hθ hs
    have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1.le
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h | h
    · linarith
    · linarith
    · -- sin θ = 0
      have : θ = 0 := by
        by_contra hne
        have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hne)
        have := Real.sin_pos_of_pos_of_lt_pi hpos h1
        linarith
      exact key 0 (by rw [this]; simp)
    · -- sin θ = 1/2
      by_cases hle : θ ≤ π / 2
      · have : θ = π / 6 := by
          apply Real.injOn_sin ⟨by linarith, hle⟩ ⟨by linarith, by linarith⟩
          rw [h, Real.sin_pi_div_six]
        exact key 1 (by rw [this]; ring)
      · have hlt : π - θ ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
        have : π - θ = π / 6 := by
          apply Real.injOn_sin hlt ⟨by linarith, by linarith⟩
          rw [Real.sin_pi_sub, h, Real.sin_pi_div_six]
        exact key 5 (by linarith)
    · -- sin θ = 1
      have : θ = π / 2 := by
        by_cases hle : θ ≤ π / 2
        · apply Real.injOn_sin ⟨by linarith, hle⟩ ⟨by linarith, by linarith⟩
          rw [h, Real.sin_pi_div_two]
        · have : π - θ = π / 2 := by
            apply Real.injOn_sin (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
            rw [Real.sin_pi_sub, h, Real.sin_pi_div_two]
          linarith
      exact key 3 (by rw [this]; ring)
  · have h := niven_angle_eq hθ hc ⟨h0, h1.le⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h | h
    · exact key 0 (by rw [h]; simp)
    · exact key 2 (by rw [h]; ring)
    · exact key 3 (by rw [h]; ring)
    · exact key 4 (by rw [h]; ring)
    · linarith

/-! ## Lemma 9 -/

/-- the angles of a triangle with three equal sides are `π/3`. -/
theorem equi_angleAt (T : Tri) (c : ℝ) (hc : ∀ i, T.oppLen i = c) (j : Fin 3) : T.angleAt j = π / 3 := by
  have hcpos : 0 < c := by
    rw [← hc 0]; unfold Tri.oppLen
    exact dist_pos.mpr (fun h => by
      have := T.indep.injective (a₁ := (0 : Fin 3) + 1) (a₂ := (0 : Fin 3) + 2) h
      exact absurd this (by decide))
  have h0 : dist (T.pts 1) (T.pts 2) = c := hc 0
  have h1 : dist (T.pts 2) (T.pts 0) = c := hc 1
  have h2 : dist (T.pts 0) (T.pts 1) = c := hc 2
  have e : ∀ p q r : Plane, dist p q = c → dist r q = c → dist p r = c → cornerAngle p q r = π / 3 := by
    intro p q r h1 h2 h3
    have hcos := Erdos634.AngleThreshold.cos_of_sides p q r (by rw [h1]; exact hcpos.ne') (by rw [h2]; exact hcpos.ne')
    rw [h1, h2, h3] at hcos
    have : Real.cos (cornerAngle p q r) = Real.cos (π / 3) := by
      rw [hcos, Real.cos_pi_div_three]; field_simp; ring
    exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith [pi_pos]⟩ this
  fin_cases j
  · exact e (T.pts 1) (T.pts 0) (T.pts 2) (by rw [dist_comm]; exact h2) h1 h0
  · exact e (T.pts 2) (T.pts 1) (T.pts 0) (by rw [dist_comm]; exact h0) h2 h1
  · exact e (T.pts 0) (T.pts 2) (T.pts 1) (by rw [dist_comm]; exact h1) h0 h2

/-- **Beeson Lemma 9** (square part): if the tile and the target are both equilateral, then `N` is a perfect square.  (Equilateral = three equal sides.)
Proof: `reptile_SWW`; a right tile or a 30-60-90 tile is not equilateral. -/
theorem lemma9_square {N : ℕ} (D : CongruentDissection N) (cm ct : ℝ) (hm : ∀ i, D.model.oppLen i = cm)
    (ht : ∀ i, D.target.oppLen i = ct) : IsSquare N := by
  have hm0 : 0 < cm := by
    rw [← hm 0]; unfold Tri.oppLen
    exact dist_pos.mpr (fun h => absurd (D.model.indep.injective (a₁ := (0 : Fin 3) + 1) (a₂ := (0 : Fin 3) + 2) h) (by decide))
  have am := equi_angleAt D.model cm hm
  have at_ := equi_angleAt D.target ct ht
  have hs : Erdos634.Draft.TheoremPConditional.SimilarTM D := ⟨ct / cm, 1, fun k => ⟨by simp [am, at_], by simp [hm, ht]; field_simp⟩⟩
  rcases reptile_SWW D hs with h | ⟨A, B, -, i, j, k, -, -, -, hk, -⟩ | ⟨-, σ, h0, -, -⟩
  · exact h
  · rw [am] at hk; linarith [pi_pos]
  · rw [am] at h0; linarith [pi_pos]

/-- sides of the scale-`k` triangle. -/
theorem big_sides (A B C : Plane) (k : ℕ) :
    dist (Erdos634.Subdivision.P A B C k 0) (Erdos634.Subdivision.P A B C 0 k) = k * dist B C ∧
    dist (Erdos634.Subdivision.P A B C 0 k) A = k * dist C A ∧
    dist A (Erdos634.Subdivision.P A B C k 0) = k * dist A B := by
  unfold Erdos634.Subdivision.P
  refine ⟨?_, ?_, ?_⟩
  · have : A + (k : ℝ) • (B - A) + ((0 : ℕ) : ℝ) • (C - A) - (A + ((0 : ℕ) : ℝ) • (B - A) + (k : ℝ) • (C - A)) = (k : ℝ) • (B - C) := by
      simp; module
    rw [dist_eq_norm, this, norm_smul, ← dist_eq_norm]; simp
  · have : A + ((0 : ℕ) : ℝ) • (B - A) + (k : ℝ) • (C - A) - A = (k : ℝ) • (C - A) := by simp
    rw [dist_eq_norm, this, norm_smul, ← dist_eq_norm]; simp
  · have : A - (A + (k : ℝ) • (B - A) + ((0 : ℕ) : ℝ) • (C - A)) = (k : ℝ) • (A - B) := by
      simp; module
    rw [dist_eq_norm, this, norm_smul, ← dist_eq_norm]; simp

/-- **Witness for Lemma 9's hypotheses**: the equilateral triangle of side `2` cut into `4` equilateral tiles (so `N = 2 * 2`, a square). -/
theorem lemma9_witness : ∃ (N : ℕ) (D : CongruentDissection N) (cm ct : ℝ),
    (∀ i, D.model.oppLen i = cm) ∧ (∀ i, D.target.oppLen i = ct) := by
  have hr : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdet : Erdos634.CertCoord.det3 0 0 2 0 1 (Real.sqrt 3) ≠ 0 := by
    unfold Erdos634.CertCoord.det3; nlinarith
  have hind : AffineIndependent ℝ ![Erdos634.CertCoord.mkPt (0 : ℝ) 0, Erdos634.CertCoord.mkPt 2 0, Erdos634.CertCoord.mkPt 1 (Real.sqrt 3)] :=
    (Erdos634.CertCoord.mkTri 0 0 2 0 1 (Real.sqrt 3) hdet).indep
  have dAB : dist (Erdos634.CertCoord.mkPt (0 : ℝ) 0) (Erdos634.CertCoord.mkPt 2 0) = 2 :=
    Erdos634.Draft.SumTwoSquares.dsq _ _ _ _ _ (by norm_num) (by norm_num)
  have dBC : dist (Erdos634.CertCoord.mkPt (2 : ℝ) 0) (Erdos634.CertCoord.mkPt 1 (Real.sqrt 3)) = 2 :=
    Erdos634.Draft.SumTwoSquares.dsq _ _ _ _ _ (by norm_num) (by nlinarith)
  have dCA : dist (Erdos634.CertCoord.mkPt (1 : ℝ) (Real.sqrt 3)) (Erdos634.CertCoord.mkPt 0 0) = 2 :=
    Erdos634.Draft.SumTwoSquares.dsq _ _ _ _ _ (by norm_num) (by nlinarith)
  refine ⟨2 * 2, Erdos634.TPHilbert.repTile _ _ _ hind 2 (by norm_num), 2, 4, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact dBC
    · exact dCA
    · exact dAB
  · obtain ⟨b1, b2, b3⟩ := big_sides (Erdos634.CertCoord.mkPt (0 : ℝ) 0) (Erdos634.CertCoord.mkPt 2 0) (Erdos634.CertCoord.mkPt 1 (Real.sqrt 3)) 2
    rw [dBC] at b1; rw [dCA] at b2; rw [dAB] at b3
    intro i
    fin_cases i
    · exact b1.trans (by norm_num)
    · exact b2.trans (by norm_num)
    · exact b3.trans (by norm_num)

end Erdos634.Draft.LaczFormal.REG6BOIS

#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.lemma1_core
#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.lemma1_witness
#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.lemma3_degree
#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.totient_eq_four
#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.totient_eq_eight
#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.lemma3_witness
#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.corollary1
#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.lemma9_square
#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.lemma9_witness
#print axioms Erdos634.Draft.LaczFormal.REG6BOIS.isMaxSegment_self
