import Erdos634.Draft.BeesonFan9Bridge
import Erdos634.Draft.BeesonColL35L36
import Erdos634.Draft.BeesonRow2Trig
import Erdos634.GammaTrapLt
import Erdos634.MarchFlank

/-!
# FAN9 steps 2-3: R-L36 and T-L38 on a real `CongruentDissection`, from `lemma31_two_c_edges` and the side-length bridge

NOTE, UNAUDITED.  Credit: Beeson-Rosu (2607.23453v3, Lemmas 31, 36, 38, Theorem 37), Beeson 1206.2229 (Lemma 8), Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `side_two_c_decomp`: under printed (i)-(v) of Lemma 31 (+ `a < b < c`), the side length is `p a + q b + r c` with `r >= 2` the number of `c`
  edges, and `q = 0` means no `b` edge on the side.
* `lemma36_geom` (R-L36): tile `(a, b, c) = lambda (km, k^2-m^2, k^2)`, side of length `lambda k^3`: no tile edge of length `b` lies on the side.
  (i) `gamma > pi/2`, (ii) `alpha/beta` irrational, (iii) no `gamma` at the corners are NAMED hypotheses; (iv) `Hyp4`, (v) `NotSingleEdge`
  and `a < b < c` are derived (the last from the extra hypothesis `km < k^2 - m^2`).
* `lemma38_geom` (T-L38): angles `3 alpha + 2 beta = pi`, `alpha/pi` irrational, target corner angles in `{2 alpha, beta, alpha + beta}`:
  (i)-(iii) of Lemma 8 are DERIVED; the side carries `r >= 2` edges of length `c`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonFan9

variable {N : ℕ}

theorem side_two_c_decomp (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2)
    (hv5 : NotSingleEdge D.toDissection k) (hiv4 : Hyp4 D k)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ p q r : ℕ, 2 ≤ r ∧
      dist (D.target.pts k) (D.target.pts (k + 1)) =
        p * dist (D.model.pts 1) (D.model.pts 2) + q * dist (D.model.pts 0) (D.model.pts 2) +
          r * dist (D.model.pts 0) (D.model.pts 1) ∧
      (q = 0 → ∀ e, OnSide D k e → elen D e ≠ dist (D.model.pts 0) (D.model.pts 2)) := by
  obtain ⟨i, i', a, a', hne, h1, h2, h3, h1', h2', h3'⟩ :=
    lemma31_two_c_edges hN D k hγ hirr hnoA hnoC hv5 hiv4 hab hbc
  obtain ⟨n, E, p, q, r, -, -, -, hsum, htwo, -, -, hq0⟩ := side_counts hN D k hab hbc
  exact ⟨p, q, r, htwo (i, a) (i', a') hne ⟨h1, h2⟩ ⟨h1', h2'⟩ h3 h3', hsum, hq0⟩

/-! ### arithmetic helpers -/

theorem cop_k_b {e f : ℤ} (h : IsCoprime e f) : IsCoprime f (f ^ 2 - e ^ 2) := by
  obtain ⟨u, v, huv⟩ := h.symm.pow_right (n := 2)
  exact ⟨u + v * f, -v, by linear_combination huv⟩

theorem cop_m_b {e f : ℤ} (h : IsCoprime e f) : IsCoprime e (f ^ 2 - e ^ 2) := by
  obtain ⟨u, v, huv⟩ := h.pow_right (n := 2)
  exact ⟨u + v * e, v, by linear_combination huv⟩

theorem not_b_mul_a {k m : ℤ} (hm : 0 < m) (hmk : m < k) (hcop : IsCoprime m k) (n : ℕ) :
    k ^ 2 - m ^ 2 ≠ (n : ℤ) * (k * m) := by
  intro h
  have hd : k ∣ m ^ 2 := ⟨k - n * m, by linear_combination -h⟩
  have hc : IsCoprime k (m ^ 2) := (hcop.symm.pow_right (n := 2))
  have hu := hc.isUnit_of_dvd' (dvd_refl k) hd
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

theorem not_a_mul_b {k m : ℤ} (hm : 0 < m) (hmk : m < k) (hcop : IsCoprime m k) (n : ℕ) :
    k * m ≠ (n : ℤ) * (k ^ 2 - m ^ 2) := by
  intro h
  have hd : (k ^ 2 - m ^ 2) ∣ k * m := ⟨n, by linear_combination h⟩
  have hc : IsCoprime (k ^ 2 - m ^ 2) (k * m) :=
    IsCoprime.mul_right (cop_k_b hcop).symm (cop_m_b hcop).symm
  have hu := hc.isUnit_of_dvd' (dvd_refl _) hd
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> nlinarith

/-! ### R-L36 on a real dissection -/

theorem lemma36_geom (hN : 0 < N) (D : CongruentDissection N) (s : Fin 3) {K M : ℤ} {lam : ℝ}
    (hM : 0 < M) (hMK : M < K) (hcop : IsCoprime M K) (hlam : 0 < lam) (hkm : K * M < K ^ 2 - M ^ 2)
    (hA : dist (D.model.pts 1) (D.model.pts 2) = lam * ((K : ℝ) * M))
    (hB : dist (D.model.pts 0) (D.model.pts 2) = lam * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2))
    (hC : dist (D.model.pts 0) (D.model.pts 1) = lam * (K : ℝ) ^ 2)
    (hL : dist (D.target.pts s) (D.target.pts (s + 1)) = lam * (K : ℝ) ^ 3)
    (hγ : Real.pi / 2 < mA D 2) (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts s) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (s + 1)) ≠ mA D 2) :
    ∀ e, OnSide D s e → elen D e ≠ dist (D.model.pts 0) (D.model.pts 2) := by
  have hK : (2 : ℤ) ≤ K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMKr : (M : ℝ) < K := by exact_mod_cast hMK
  have hkmr : (K : ℝ) * M < (K : ℝ) ^ 2 - (M : ℝ) ^ 2 := by exact_mod_cast hkm
  have hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2) := by
    rw [hA, hB]; exact mul_lt_mul_of_pos_left hkmr hlam
  have hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1) := by
    rw [hB, hC]; exact mul_lt_mul_of_pos_left (by nlinarith) hlam
  have hKpos : (0 : ℝ) < K := by linarith
  have hlt3 : lam * (K : ℝ) ^ 2 < lam * (K : ℝ) ^ 3 :=
    mul_lt_mul_of_pos_left (by nlinarith [pow_pos hKpos 2]) hlam
  have hv5 : NotSingleEdge D.toDissection s := by
    intro i j hij
    have hd : dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = lam * (K : ℝ) ^ 3 := by
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hL
      · rw [h1, h2, dist_comm]; exact hL
    have hel : elen D (i, j) = lam * (K : ℝ) ^ 3 := hd
    rcases elen_cases D (i, j) with h | h | h <;> rw [h] at hel <;> linarith
  have hiv4 : Hyp4 D s := by
    left
    refine ⟨?_, ?_⟩
    · rintro ⟨n, hn⟩
      rw [hA, hB] at hn
      have : (K : ℝ) ^ 2 - (M : ℝ) ^ 2 = n * ((K : ℝ) * M) := by
        have := hn; nlinarith [hlam]
      exact not_b_mul_a hM hMK hcop n (by exact_mod_cast this)
    · rintro ⟨n, hn⟩
      rw [hA, hB] at hn
      have : (K : ℝ) * M = n * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2) := by nlinarith [hlam]
      exact not_a_mul_b hM hMK hcop n (by exact_mod_cast this)
  obtain ⟨p, q, r, hr2, hsum, hq0⟩ := side_two_c_decomp hN D s hγ hirr hnoA hnoC hv5 hiv4 hab hbc
  rw [hL, hA, hB, hC] at hsum
  have hz : (p : ℝ) * (K * M) + q * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2) + r * (K : ℝ) ^ 2 = (K : ℝ) ^ 3 := by
    have : lam * ((p : ℝ) * (K * M) + q * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2) + r * (K : ℝ) ^ 2 - (K : ℝ) ^ 3) = 0 := by
      linear_combination -hsum
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hlam.ne'
    · linarith
  have hzZ : (p : ℤ) * (K * M) + q * (K ^ 2 - M ^ 2) + r * K ^ 2 = K * K ^ 2 := by
    have : ((p : ℤ) * (K * M) + q * (K ^ 2 - M ^ 2) + r * K ^ 2 : ℤ) = ((K ^ 3 : ℤ)) := by
      exact_mod_cast hz
    linear_combination this
  have hq : (q : ℤ) = 0 :=
    Erdos634.BeesonColL35L36.lemma36 hM hMK hcop (Int.natCast_nonneg p) (Int.natCast_nonneg q)
      (by exact_mod_cast (by omega : 1 ≤ r)) hzZ
  exact hq0 (by exact_mod_cast hq)

#print axioms lemma36_geom

/-! ### T-L38 on a real dissection -/

theorem lemma38_geom (hN : 0 < N) (D : CongruentDissection N) (s : Fin 3)
    (h3 : 3 * mA D 0 + 2 * mA D 1 = Real.pi) (H1 : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi)
    (hshape : ∀ j : Fin 3, cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = 2 * mA D 0 ∨
      cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = mA D 1 ∨
      cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = mA D 0 + mA D 1)
    (hv5 : NotSingleEdge D.toDissection s)
    (hiv : (¬ ∃ n : ℕ, dist (D.model.pts 0) (D.model.pts 2) = n * dist (D.model.pts 1) (D.model.pts 2)) ∧
      (¬ ∃ n : ℕ, dist (D.model.pts 1) (D.model.pts 2) = n * dist (D.model.pts 0) (D.model.pts 2)))
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ p q r : ℕ, 2 ≤ r ∧
      dist (D.target.pts s) (D.target.pts (s + 1)) =
        p * dist (D.model.pts 1) (D.model.pts 2) + q * dist (D.model.pts 0) (D.model.pts 2) +
          r * dist (D.model.pts 0) (D.model.pts 1) := by
  have hsum := mA_sum D
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hγ : Real.pi / 2 < mA D 2 := by linarith
  have hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1 :=
    (Erdos634.BeesonRow2.lemma38_arith (mA D 0) (mA D 1) h3 hβ H1).2
  have hlt : ∀ j : Fin 3,
      cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) < mA D 2 := by
    intro j
    rcases hshape j with h | h | h <;> rw [h] <;> linarith
  have hnoA : ∀ i, (D.tile i).localAngle (D.target.pts s) ≠ mA D 2 := fun i h =>
    absurd ((localAngle_le_corner D.toDissection i s).trans_lt (hlt s)) (by rw [h]; exact lt_irrefl _)
  have hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (s + 1)) ≠ mA D 2 := fun i h =>
    absurd ((localAngle_le_corner D.toDissection i (s + 1)).trans_lt (hlt (s + 1))) (by rw [h]; exact lt_irrefl _)
  obtain ⟨p, q, r, hr, hs, -⟩ := side_two_c_decomp hN D s hγ hirr hnoA hnoC hv5 (Or.inl hiv) hab hbc
  exact ⟨p, q, r, hr, hs⟩

#print axioms lemma38_geom

end Erdos634.Draft.BeesonFan9
