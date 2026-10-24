import Mathlib
import Erdos634.Draft.BeesonMap36d
import Erdos634.Draft.BeesonMap36g

/-!
# Beeson 1206.1974 v7, Theorem 7.6: the ANGLE clauses, corrected (batch internal working notes, row BM-T76)

NOTE, UNAUDITED.  2026-10-24.  Credit: Michael Beeson (1206.1974 v7 Thm 7.6, Lemma 4.3, 7.4), Beeson-Rosu, Laczkovich,
Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Thm 7.6 (ABC isosceles with base angles beta or equilateral, tiled by a triangle similar to half of ABC, alpha a
rational multiple of pi): (i) N even and N/2 a square, or (ii) N a square and beta = pi/4, or (iii) N/2 three times a square
and beta = pi/6 and alpha = 2 beta = pi/3.
Two printed slips, both visible in the printed proof: (a) Case 1 (`alpha = beta = pi/4`) concludes "N is even, so (i)", but there
`N = (p+r)^2` is a square (and `BeesonOther1206F.lemma20_N_even_false` gives N = 9), so the clause that holds is (ii), not (i);
(b) clause (iii) omits the equilateral case `alpha = pi/6, beta = pi/3` that the printed proof's Case 2 treats ("the case when ABC
is equilateral").  Corrected statement (`rat_branch_angles`, real `CongruentDissection`, any `N`, reflections allowed):
  (i)   N = 2 k^2   (no angle information; alpha is any rational multiple of pi), or
  (ii)  N a square and alpha = beta = pi/4, or
  (iii) N = 6 k^2 and (alpha, beta) = (pi/3, pi/6) [apex 2 pi/3] or (pi/6, pi/3) [ABC equilateral].
Cases are mutually exclusive for N > 0 (`rat_branch_exclusive`), so the angle clauses read as implications:
`sq_imp_pi4` (N square => alpha = beta = pi/4), `six_imp_angles`.  Witness: the 4-tile right isosceles dissection (`wit_branch_angles`).
No witness for (iii) exists as a real dissection in the corpus (no 6- or 54-tile 30-60-90 `CongruentDissection` built).
-/

open scoped Classical

namespace Erdos634.BeesonMap36

open Erdos634.Geometry Erdos634.CertCoord Erdos634.EdgeWordConversion Erdos634.Draft.LaczFormal
  Erdos634.Draft.TheoremPConditional Erdos634.BeesonFan3 Erdos634.BeesonFan2 Erdos634.BeesonMap24c Erdos634.Draft.G3CAng Erdos634.Subdivision IntermediateField

theorem half_cases_angles {lam : ℝ} {N p : ℕ} (hirr : Irrational lam) (hlam0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    {α : ℝ} (q : ℚ) (hq : α = q * Real.pi) (h0 : 0 < α) (h2 : α < Real.pi / 2) (hp : 0 < p)
    (hs : Real.sin α = lam / p) :
    (IsSquare N ∧ α = Real.pi / 4) ∨ ∃ k : ℕ, N = 6 * k ^ 2 ∧ α = Real.pi / 3 := by
  have hpi := Real.pi_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hc2 : Real.cos (2 * α) = 1 - (N : ℝ) / (p : ℝ) ^ 2 := by
    rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq α, hs]
    have : lam ^ 2 = N / 2 := by linarith
    field_simp
    nlinarith [this]
  have hmem := niven (θ := 2 * α) ⟨2 * q, by rw [hq]; push_cast; ring⟩ ⟨1 - (N : ℚ) / (p : ℚ) ^ 2, by rw [hc2]; push_cast; ring⟩
  have hlt1 : Real.cos (2 * α) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * α) le_rfl (by linarith) (by linarith)
    simpa using this
  have hgt1 : -1 < Real.cos (2 * α) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * α) (y := Real.pi) (by linarith) le_rfl (by linarith)
    simpa using this
  rw [hc2] at hmem hlt1 hgt1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  rcases hmem with h | h | h | h | h
  · exfalso; linarith
  · -- 2N = 3 p^2
    right
    have h1 : (N : ℝ) / (p : ℝ) ^ 2 = 3 / 2 := by linarith
    have h3 := (div_eq_iff hp2.ne').mp h1
    have h3' : 2 * N = 3 * p ^ 2 := by
      have : (2 * N : ℝ) = 3 * (p : ℝ) ^ 2 := by linarith
      exact_mod_cast this
    have hd : 2 ∣ 3 * p ^ 2 := h3' ▸ dvd_mul_right 2 N
    have hd2 : 2 ∣ p := by
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with h | h
      · omega
      · exact Nat.prime_two.dvd_of_dvd_pow h
    obtain ⟨k, rfl⟩ := hd2
    refine ⟨k, ?_, ?_⟩
    · have : 2 * N = 2 * (6 * k ^ 2) := by rw [h3']; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
    · -- cos (2 alpha) = -1/2 with 2 alpha in (0, pi)
      have hc : Real.cos (2 * α) = Real.cos (2 * Real.pi / 3) := by
        have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_three, hc2]; linarith
      have := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩ hc
      linarith
  · -- N = p^2
    left
    have h1 : (N : ℝ) / (p : ℝ) ^ 2 = 1 := by linarith
    have h3 := (div_eq_iff hp2.ne').mp h1
    refine ⟨⟨p, ?_⟩, ?_⟩
    · have : (N : ℝ) = (p * p : ℕ) := by push_cast; nlinarith
      exact_mod_cast this
    · have hc : Real.cos (2 * α) = Real.cos (Real.pi / 2) := by
        rw [Real.cos_pi_div_two, hc2]; linarith
      have := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩ hc
      linarith
  · -- 2N = p^2: lam rational
    exfalso
    have h1 : (N : ℝ) / (p : ℝ) ^ 2 = 1 / 2 := by linarith
    have h3 := (div_eq_iff hp2.ne').mp h1
    apply hirr
    refine ⟨(p : ℚ) / 2, ?_⟩
    have hl2 : lam ^ 2 = ((p : ℝ) / 2) ^ 2 := by
      have : lam ^ 2 = N / 2 := by linarith
      rw [this]; nlinarith
    have := (pow_left_inj₀ hlam0.le (by positivity) two_ne_zero).mp hl2
    push_cast; linarith
  · exfalso; linarith


theorem rat_branch_alpha {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hq : ∃ q : ℚ, α = q * Real.pi) :
    (∃ k : ℕ, N = 2 * k ^ 2) ∨ (IsSquare N ∧ α = Real.pi / 4) ∨
      (∃ k : ℕ, N = 6 * k ^ 2 ∧ α = Real.pi / 3) ∨ (∃ k : ℕ, N = 6 * k ^ 2 ∧ α = Real.pi / 6) := by
  obtain ⟨q, hqα⟩ := hq
  obtain ⟨D', hright, hc, hiso, hbase, m0, m1, m2, t0, t2, t1⟩ := normal_form D ht hg
  have hN0 : 0 < N := N_pos D
  have hα0 : 0 < α := by
    rw [← m2]; exact Erdos634.MarchFlank.cornerAngle_pos D'.model 2
  have hβ0 : 0 < β := by
    rw [← m0]; exact Erdos634.MarchFlank.cornerAngle_pos D'.model 0
  have hsum := D'.model.angleAt_sum
  rw [m0, m1, m2] at hsum
  have hpi := Real.pi_pos
  have hα2 : α < Real.pi / 2 := by linarith
  have hβα : β = Real.pi / 2 - α := by linarith
  -- c = 1, sides a = sin alpha, b = cos alpha
  have hcirc : Erdos634.Geometry.A1Field.circD D'.model = 1 := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 1
    have e2 : sideLen D' 2 = D'.model.oppLen 1 := rfl
    rw [← e2, hc, m1, Real.sin_pi_div_two] at h1
    linarith
  have ha : sideLen D' 0 = Real.sin α := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 2
    have e0 : sideLen D' 0 = D'.model.oppLen 2 := rfl
    rw [← e0, hcirc, m2] at h1
    linarith
  have hb : sideLen D' 1 = Real.cos α := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 0
    have e1 : sideLen D' 1 = D'.model.oppLen 0 := rfl
    rw [← e1, hcirc, m0, hβα, Real.sin_pi_div_two_sub] at h1
    linarith
  set lam : ℝ := Real.sqrt ((N : ℝ) / 2) with hlamdef
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam : 2 * lam ^ 2 = N := by
    rw [hlamdef, Real.sq_sqrt (by positivity)]; ring
  by_cases hirr : Irrational lam
  swap
  · -- lam rational: N is twice a square
    left
    have hr : lam ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp hirr
    obtain ⟨r, hr⟩ := hr
    have hsq : ((2 * N : ℕ) : ℚ) = (2 * r) * (2 * r) := by
      have : ((2 * N : ℕ) : ℝ) = ((2 * r : ℚ) : ℝ) * ((2 * r : ℚ) : ℝ) := by
        push_cast; rw [hr]; nlinarith [hlam]
      exact_mod_cast this
    have hIs : IsSquare ((2 * N : ℕ) : ℚ) := ⟨2 * r, hsq⟩
    obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp hIs
    exact two_of_sq hm
  · rcases l74_full D' hirr hlam0 hlam hright hc hiso hbase with ⟨hia, hib⟩ | ⟨p, q', r, s, t, u, -, -, -, -, hp, hap, -⟩
    · -- a, b in Q(lam)
      obtain ⟨x, y, hxy⟩ := mem_adjoin_quad hlam hia
      obtain ⟨z, w, hzw⟩ := mem_adjoin_quad hlam hib
      rw [ha] at hxy
      rw [hb] at hzw
      obtain ⟨hsi, hsd⟩ := quad_minpoly hlam hxy
      obtain ⟨hci, hcd⟩ := quad_minpoly hlam hzw
      rcases alpha_cases q hqα hα0 hα2 hsi hsd hci hcd with h | h | h
      · -- alpha = pi/3: sin = sqrt 3 / 2
        right; right; left
        have hs3 : Real.sqrt ((3 : ℕ) : ℝ) = ((2 * x : ℚ) : ℝ) * lam + ((2 * y : ℚ) : ℝ) := by
          have h1 : Real.sin α = Real.sqrt 3 / 2 := by rw [h]; exact Real.sin_pi_div_three
          push_cast; linarith
        obtain ⟨hx, -, hN⟩ := quad_sqrt hirr hlam Nat.prime_three hs3
        obtain ⟨k, hk⟩ := six_of_N3 hx hN
        exact ⟨k, hk, h⟩
      · -- alpha = pi/4
        right; left
        have hs2 : Real.sqrt ((2 : ℕ) : ℝ) = ((2 * x : ℚ) : ℝ) * lam + ((2 * y : ℚ) : ℝ) := by
          have h1 : Real.sin α = Real.sqrt 2 / 2 := by rw [h]; exact Real.sin_pi_div_four
          push_cast; linarith
        obtain ⟨hx, -, hN⟩ := quad_sqrt hirr hlam Nat.prime_two hs2
        exact ⟨isSquare_of_N2 hx hN, h⟩
      · -- alpha = pi/6: cos = sqrt 3 / 2
        right; right; right
        have hs3 : Real.sqrt ((3 : ℕ) : ℝ) = ((2 * z : ℚ) : ℝ) * lam + ((2 * w : ℚ) : ℝ) := by
          have h1 : Real.cos α = Real.sqrt 3 / 2 := by rw [h]; exact Real.cos_pi_div_six
          push_cast; linarith
        obtain ⟨hx, -, hN⟩ := quad_sqrt hirr hlam Nat.prime_three hs3
        obtain ⟨k, hk⟩ := six_of_N3 hx hN
        exact ⟨k, hk, h⟩
    · -- AB made of a edges: sin alpha = lam / p
      rw [ha] at hap
      rcases half_cases_angles hirr hlam0 hlam q hqα hα0 hα2 hp hap with h | ⟨k, hk, hα3⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨k, hk, hα3⟩))


theorem rat_branch_angles {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hq : ∃ q : ℚ, α = q * Real.pi) :
    (∃ k : ℕ, N = 2 * k ^ 2) ∨ (IsSquare N ∧ α = Real.pi / 4 ∧ β = Real.pi / 4) ∨
      (∃ k : ℕ, N = 6 * k ^ 2 ∧ α = Real.pi / 3 ∧ β = Real.pi / 6) ∨
      (∃ k : ℕ, N = 6 * k ^ 2 ∧ α = Real.pi / 6 ∧ β = Real.pi / 3) := by
  -- angle sum of the model: alpha + beta = pi/2
  obtain ⟨σ, h0, h1, h2⟩ := ht
  have hsum := D.model.angleAt_sum
  have hperm : D.model.angleAt 0 + D.model.angleAt 1 + D.model.angleAt 2 = α + β + Real.pi / 2 := by
    have e : ∀ f : Fin 3 → ℝ, ∀ τ : Equiv.Perm (Fin 3), f (τ 0) + f (τ 1) + f (τ 2) = f 0 + f 1 + f 2 := by
      intro f τ
      have := Equiv.sum_comp τ f
      simpa [Fin.sum_univ_three] using this
    have := e D.model.angleAt σ
    rw [h0, h1, h2] at this
    linarith
  have hβ : β = Real.pi / 2 - α := by linarith
  rcases rat_branch_alpha D ⟨σ, h0, h1, h2⟩ hg hq with h | ⟨h, ha⟩ | ⟨k, hk, ha⟩ | ⟨k, hk, ha⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, ha, by rw [hβ, ha]; ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk, ha, by rw [hβ, ha]; ring⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, hk, ha, by rw [hβ, ha]; ring⟩))

/-- helper: `a k^2 = m^2`, `k > 0`, `a` not a square: impossible. -/
theorem no_sq_mul {a k m : ℕ} (ha : ¬ IsSquare a) (hk : 0 < k) (h : a * k ^ 2 = m ^ 2) : False := by
  apply ha
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have : IsSquare (a : ℚ) := ⟨(m : ℚ) / k, by
    have h' : (a : ℚ) * (k : ℚ) ^ 2 = (m : ℚ) ^ 2 := by exact_mod_cast h
    field_simp; nlinarith [h']⟩
  exact Rat.isSquare_natCast_iff.mp this

theorem not_sq_2 : ¬ IsSquare 2 := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega
theorem not_sq_3 : ¬ IsSquare 3 := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega
theorem not_sq_6 : ¬ IsSquare 6 := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

/-- Printed clause (ii), corrected hypothesis-to-conclusion form: `N` a square forces `alpha = beta = pi/4`. -/
theorem sq_imp_pi4 {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hq : ∃ q : ℚ, α = q * Real.pi) (hN : IsSquare N) :
    α = Real.pi / 4 ∧ β = Real.pi / 4 := by
  have hN0 := N_pos D
  obtain ⟨m, hm⟩ := hN
  rcases rat_branch_angles D ht hg hq with ⟨k, hk⟩ | ⟨-, h⟩ | ⟨k, hk, -⟩ | ⟨k, hk, -⟩
  · exfalso
    have hk0 : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | h; · simp at hk; omega
                           · exact h
    exact no_sq_mul not_sq_2 hk0 (by rw [← hk, hm]; ring)
  · exact h
  · exfalso
    have hk0 : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | h; · simp at hk; omega
                           · exact h
    exact no_sq_mul not_sq_6 hk0 (by rw [← hk, hm]; ring)
  · exfalso
    have hk0 : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | h; · simp at hk; omega
                           · exact h
    exact no_sq_mul not_sq_6 hk0 (by rw [← hk, hm]; ring)

/-- Printed clause (iii), corrected: `N = 6 k^2` forces `(alpha, beta) = (pi/3, pi/6)` or `(pi/6, pi/3)` (ABC equilateral). -/
theorem six_imp_angles {N k : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hq : ∃ q : ℚ, α = q * Real.pi) (hk : N = 6 * k ^ 2) :
    (α = Real.pi / 3 ∧ β = Real.pi / 6) ∨ (α = Real.pi / 6 ∧ β = Real.pi / 3) := by
  have hN0 := N_pos D
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk; omega
    · exact h
  rcases rat_branch_angles D ht hg hq with ⟨j, hj⟩ | ⟨⟨m, hm⟩, -⟩ | ⟨j, -, h1, h2⟩ | ⟨j, -, h1, h2⟩
  · exfalso
    -- 2 j^2 = 6 k^2  =>  j^2 = 3 k^2
    exact no_sq_mul (m := j) not_sq_3 hk0 (by linarith)
  · exfalso
    exact no_sq_mul not_sq_6 hk0 (by rw [← hk, hm]; ring)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

set_option maxHeartbeats 1600000 in
theorem wit_branch_angles :
    ∃ (N : ℕ) (D : CongruentDissection N), TileAngles D (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      TgtAngles D (Real.pi / 4) (Real.pi / 4) (2 * (Real.pi / 4)) ∧ (∃ q : ℚ, Real.pi / 4 = q * Real.pi) ∧ IsSquare N := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  have hT0 : witD.target.pts 0 = mkPt 0 0 := rfl
  have hT1 : witD.target.pts 1 = mkPt 1 1 := by
    show P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 2 0 = mkPt 1 1
    ext i; fin_cases i <;> simp [P] <;> norm_num
  have hT2 : witD.target.pts 2 = mkPt 2 0 := by
    show P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 0 2 = mkPt 2 0
    ext i; fin_cases i <;> simp [P] <;> norm_num
  have hM0 : witD.model.pts 0 = mkPt 0 0 := rfl
  have hM1 : witD.model.pts 1 = mkPt (1 / 2) (1 / 2) := rfl
  have hM2 : witD.model.pts 2 = mkPt 1 0 := rfl
  have d : ∀ (p q : Plane) (r : ℝ), 0 ≤ r → dist p q ^ 2 = r ^ 2 → dist p q = r :=
    fun p q r hr h => Erdos634.Draft.FluxWitness.dist_of_sq' hr h
  have mo0 : witD.model.oppLen 0 = Real.sqrt 2 / 2 := by
    show dist (witD.model.pts 1) (witD.model.pts 2) = _
    rw [hM1, hM2]; exact d _ _ _ (by positivity) (by rw [dist_sq_mkPt]; nlinarith)
  have mo1 : witD.model.oppLen 1 = 1 := by
    show dist (witD.model.pts 2) (witD.model.pts 0) = _
    rw [hM2, hM0]; exact d _ _ _ (by norm_num) (by rw [dist_sq_mkPt]; norm_num)
  have mo2 : witD.model.oppLen 2 = Real.sqrt 2 / 2 := by
    show dist (witD.model.pts 0) (witD.model.pts 1) = _
    rw [hM0, hM1]; exact d _ _ _ (by positivity) (by rw [dist_sq_mkPt]; nlinarith)
  have to0 : witD.target.oppLen 0 = Real.sqrt 2 := by
    show dist (witD.target.pts 1) (witD.target.pts 2) = _
    rw [hT1, hT2]; exact d _ _ _ hs0.le (by rw [dist_sq_mkPt]; norm_num)
  have to1 : witD.target.oppLen 1 = 2 := by
    show dist (witD.target.pts 2) (witD.target.pts 0) = _
    rw [hT2, hT0]; exact d _ _ _ (by norm_num) (by rw [dist_sq_mkPt]; norm_num)
  have to2 : witD.target.oppLen 2 = Real.sqrt 2 := by
    show dist (witD.target.pts 0) (witD.target.pts 1) = _
    rw [hT0, hT1]; exact d _ _ _ hs0.le (by rw [dist_sq_mkPt]; norm_num)
  have cpi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hcpi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have inj : ∀ {x y : ℝ}, 0 ≤ x → x ≤ Real.pi → 0 ≤ y → y ≤ Real.pi → Real.cos x = Real.cos y → x = y :=
    fun hx1 hx2 hy1 hy2 h => Real.injOn_cos ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ h
  have ang := fun (T : Erdos634.Geometry.Tri) (k : Fin 3) => Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
  -- model angles
  have mc1 : Real.cos (witD.model.angleAt 1) = 0 := by
    rw [cos_angleAt_opp witD.model 1 (by show 0 < witD.model.oppLen 2; rw [mo2]; positivity)
      (by show 0 < witD.model.oppLen 0; rw [mo0]; positivity)]
    show (witD.model.oppLen 2 ^ 2 + witD.model.oppLen 0 ^ 2 - witD.model.oppLen 1 ^ 2) / _ = 0
    rw [mo0, mo1, mo2, div_eq_zero_iff]; left; nlinarith [hs]
  have ma1 : witD.model.angleAt 1 = Real.pi / 2 :=
    inj (ang _ _).1 (ang _ _).2 (by positivity) (by linarith) (mc1.trans hcpi2.symm)
  have mc0 : Real.cos (witD.model.angleAt 0) = Real.sqrt 2 / 2 := by
    rw [cos_angleAt_opp witD.model 0 (by show 0 < witD.model.oppLen 1; rw [mo1]; norm_num)
      (by show 0 < witD.model.oppLen 2; rw [mo2]; positivity)]
    show (witD.model.oppLen 1 ^ 2 + witD.model.oppLen 2 ^ 2 - witD.model.oppLen 0 ^ 2) / (2 * witD.model.oppLen 1 * witD.model.oppLen 2) = _
    rw [mo0, mo1, mo2, div_eq_iff (by positivity)]
    nlinarith [hs]
  have ma0 : witD.model.angleAt 0 = Real.pi / 4 :=
    inj (ang _ _).1 (ang _ _).2 (by positivity) (by linarith) (mc0.trans cpi4.symm)
  have ma2 : witD.model.angleAt 2 = Real.pi / 4 := by
    have := witD.model.angleAt_sum; rw [ma0, ma1] at this; linarith
  -- target angles
  have tc1 : Real.cos (witD.target.angleAt 1) = 0 := by
    rw [cos_angleAt_opp witD.target 1 (by show 0 < witD.target.oppLen 2; rw [to2]; positivity)
      (by show 0 < witD.target.oppLen 0; rw [to0]; positivity)]
    show (witD.target.oppLen 2 ^ 2 + witD.target.oppLen 0 ^ 2 - witD.target.oppLen 1 ^ 2) / _ = 0
    rw [to0, to1, to2, div_eq_zero_iff]; left; nlinarith [hs]
  have ta1 : witD.target.angleAt 1 = Real.pi / 2 :=
    inj (ang _ _).1 (ang _ _).2 (by positivity) (by linarith) (tc1.trans hcpi2.symm)
  have tc0 : Real.cos (witD.target.angleAt 0) = Real.sqrt 2 / 2 := by
    rw [cos_angleAt_opp witD.target 0 (by show 0 < witD.target.oppLen 1; rw [to1]; norm_num)
      (by show 0 < witD.target.oppLen 2; rw [to2]; positivity)]
    show (witD.target.oppLen 1 ^ 2 + witD.target.oppLen 2 ^ 2 - witD.target.oppLen 0 ^ 2) / (2 * witD.target.oppLen 1 * witD.target.oppLen 2) = _
    rw [to0, to1, to2, div_eq_iff (by positivity)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show Real.sqrt 2 / 2 * (2 * 2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) by ring, h2]
    ring
  have ta0 : witD.target.angleAt 0 = Real.pi / 4 :=
    inj (ang _ _).1 (ang _ _).2 (by positivity) (by linarith) (tc0.trans cpi4.symm)
  have ta2 : witD.target.angleAt 2 = Real.pi / 4 := by
    have := witD.target.angleAt_sum; rw [ta0, ta1] at this; linarith
  have htile : TileAngles (N := 2 * 2) witD (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) := by
    refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩
    · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide, ma0]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide, ma2]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide, ma1]
  have htg : TgtAngles (N := 2 * 2) witD (Real.pi / 4) (Real.pi / 4) (2 * (Real.pi / 4)) := by
    refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩
    · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide, ta0]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide, ta2]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide, ta1]; ring
  exact ⟨2 * 2, witD, htile, htg, ⟨1 / 4, by push_cast; ring⟩, ⟨2, rfl⟩⟩

#print axioms Erdos634.BeesonMap36.rat_branch_angles

end Erdos634.BeesonMap36
