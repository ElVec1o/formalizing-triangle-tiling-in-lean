import Erdos634.Draft.Wk104F

/-!
# Wk104G: DCG 19 Theorem 2 for every `7 <= n <= 18`, 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 2.  The only per-`n` input is a sign check of the greedy
sequence at `cos (2π/n)`: an enclosure `L/S <= cos (2π/n) <= (L+1)/S`, `S = 10^30` (proved from the sign of the Chebyshev polynomial `U_{n-1}`; the
integer `L` was proposed by `bc` and is re-proved here), followed by integer interval arithmetic, all by `decide +kernel` (no `native_decide`).
-/

namespace Erdos634.Draft.Wk104

open Polynomial
open Erdos634.Draft.Wk56

/-- the scale -/
def Sc : ℤ := 10 ^ 30

/-- `U_k (L/S) * S^k` and the next one -/
def uInt (L : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 2 * L)
  | k + 1 => ((uInt L k).2, 2 * L * (uInt L k).2 - Sc ^ 2 * (uInt L k).1)

theorem Sc_pos : (0:ℝ) < (Sc : ℝ) := by unfold Sc; positivity

theorem uInt_spec (L : ℤ) (k : ℕ) :
    ((uInt L k).1 : ℝ) = (Chebyshev.U ℝ k).eval ((L:ℝ) / (Sc:ℝ)) * (Sc:ℝ) ^ k ∧
    ((uInt L k).2 : ℝ) = (Chebyshev.U ℝ (k + 1 : ℕ)).eval ((L:ℝ) / (Sc:ℝ)) * (Sc:ℝ) ^ (k + 1) := by
  have hS := Sc_pos.ne'
  induction k with
  | zero =>
    constructor
    · simp [uInt]
    · simp [uInt]; field_simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have hrec : Chebyshev.U ℝ ((k + 1 + 1 : ℕ) : ℤ) = 2 * X * Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) - Chebyshev.U ℝ (k : ℤ) := by
      have := Chebyshev.U_add_two ℝ (k : ℤ)
      push_cast
      rw [show (k:ℤ) + 1 + 1 = (k:ℤ) + 2 by ring]
      exact this
    rw [hrec]
    simp only [uInt, eval_sub, eval_mul, eval_ofNat, eval_X]
    push_cast
    push_cast at h1 h2
    rw [h1, h2]
    field_simp
    ring

/-- sign of `sin (n θ)` from the integer value, `n = m + 1` -/
theorem uInt_sin {L : ℤ} {m : ℕ} {θ : ℝ} (hθ : Real.cos θ = (L:ℝ) / (Sc:ℝ)) :
    ((uInt L m).1 : ℝ) * Real.sin θ = Real.sin (((m:ℝ) + 1) * θ) * (Sc:ℝ) ^ m := by
  rw [(uInt_spec L m).1, ← hθ]
  have := Chebyshev.U_real_cos θ (m : ℤ)
  push_cast at this
  rw [mul_right_comm, this]

/-- the enclosure of `cos (2π/n)` -/
theorem cos_encl (n : ℕ) (hn : 7 ≤ n) (L : ℤ) (m : ℕ) (hm : m + 1 = n)
    (hsl : 0 < (uInt L m).1) (hsh : (uInt (L + 1) m).1 < 0)
    (w1 w2 : ℝ) (h3 : Real.cos (3 * Real.pi / n) ≤ w1) (h1 : w2 ≤ Real.cos (Real.pi / n))
    (hw1 : w1 < (L:ℝ) / (Sc:ℝ)) (hw2 : ((L + 1 : ℤ) : ℝ) / (Sc:ℝ) < w2) :
    (L:ℝ) / (Sc:ℝ) ≤ Real.cos (2 * Real.pi / n) ∧ Real.cos (2 * Real.pi / n) ≤ ((L + 1 : ℤ) : ℝ) / (Sc:ℝ) := by
  have hS := Sc_pos
  have hpi := Real.pi_pos
  have hn7 : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hnm : ((m:ℝ) + 1) = n := by exact_mod_cast hm
  have a1 : 0 < Real.pi / n := by positivity
  have a3 : 3 * Real.pi / n ≤ Real.pi := by
    rw [div_le_iff₀ hn0]; nlinarith
  have a2 : 2 * Real.pi / n ≤ Real.pi := by
    rw [div_le_iff₀ hn0]; nlinarith
  -- the angle of a point of the window
  have angle : ∀ x : ℝ, w1 < x → x < w2 → ∃ θ, Real.cos θ = x ∧ Real.pi / n < θ ∧ θ < 3 * Real.pi / n := by
    intro x x1 x2
    have xl : -1 ≤ x := le_trans (Real.neg_one_le_cos _) (le_of_lt (lt_of_le_of_lt h3 x1))
    have xu : x ≤ 1 := le_of_lt (lt_of_lt_of_le x2 (le_trans h1 (Real.cos_le_one _)))
    refine ⟨Real.arccos x, Real.cos_arccos xl xu, ?_, ?_⟩
    · by_contra h
      push_neg at h
      have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg x) (le_trans (by rw [div_le_iff₀ hn0]; nlinarith : Real.pi / n ≤ Real.pi) (le_refl _)) h
      rw [Real.cos_arccos xl xu] at this
      linarith
    · by_contra h
      push_neg at h
      have := Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg (by positivity) hn0.le) (Real.arccos_le_pi x) h
      rw [Real.cos_arccos xl xu] at this
      linarith
  have sinpos : ∀ θ : ℝ, Real.pi / n < θ → θ < 3 * Real.pi / n → 0 < Real.sin θ := by
    intro θ t1 t2
    exact Real.sin_pos_of_pos_of_lt_pi (lt_trans a1 t1) (lt_of_lt_of_le t2 a3)
  have lh : (L:ℝ) / (Sc:ℝ) < ((L + 1 : ℤ) : ℝ) / (Sc:ℝ) := by
    apply div_lt_div_of_pos_right _ hS
    push_cast; linarith
  constructor
  · obtain ⟨θ, hθ, t1, t2⟩ := angle _ hw1 (lt_trans lh hw2)
    have key := uInt_sin (m := m) hθ
    rw [hnm] at key
    have pos : 0 < Real.sin ((n:ℝ) * θ) := by
      have h0 : 0 < ((uInt L m).1 : ℝ) * Real.sin θ := mul_pos (by exact_mod_cast hsl) (sinpos θ t1 t2)
      rw [key] at h0
      exact pos_of_mul_pos_left h0 (pow_pos hS m).le
    have gt : 2 * Real.pi / n < θ := by
      by_contra h
      push_neg at h
      have u1 : Real.pi < (n:ℝ) * θ := by rw [div_lt_iff₀ hn0] at t1; linarith
      have u2 : (n:ℝ) * θ ≤ 2 * Real.pi := by rw [le_div_iff₀ hn0] at h; linarith
      have : Real.sin ((n:ℝ) * θ - 2 * Real.pi) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      rw [Real.sin_sub_two_pi] at this
      linarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (div_nonneg (by positivity) hn0.le) (le_trans t2.le a3) gt
    rw [hθ] at this
    exact this.le
  · obtain ⟨θ, hθ, t1, t2⟩ := angle _ (lt_trans hw1 lh) hw2
    have key := uInt_sin (m := m) hθ
    rw [hnm] at key
    have neg : Real.sin ((n:ℝ) * θ) < 0 := by
      have h0 : ((uInt (L+1) m).1 : ℝ) * Real.sin θ < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hsh) (sinpos θ t1 t2)
      rw [key] at h0
      by_contra h
      push_neg at h
      exact absurd h0 (not_lt.mpr (mul_nonneg h (pow_pos hS m).le))
    have lt : θ < 2 * Real.pi / n := by
      by_contra h
      push_neg at h
      have u1 : 2 * Real.pi ≤ (n:ℝ) * θ := by rw [div_le_iff₀ hn0] at h; linarith
      have u2 : (n:ℝ) * θ < 3 * Real.pi := by rw [lt_div_iff₀ hn0] at t2; linarith
      have : 0 ≤ Real.sin ((n:ℝ) * θ - 2 * Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_two_pi] at this
      linarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_trans a1.le t1.le) a2 lt
    rw [hθ] at this
    exact this.le

/-! ## integer interval arithmetic for the greedy sequence -/

/-- enclosures `(al, au, bl, bu, el, eu)` of `S (a, b, e)` -/
structure Box where
  al : ℤ
  au : ℤ
  bl : ℤ
  bu : ℤ
  el : ℤ
  eu : ℤ

/-- one greedy step, outward rounding, `c` in `[L/S, (L+1)/S]` -/
def Box.step (L : ℤ) (B : Box) : Box :=
  ⟨(2 * L * B.al) / Sc - B.eu, -((-(2 * (L + 1) * B.au)) / Sc) - B.el, B.al, B.au, B.bl, B.bu⟩

def box (L : ℤ) : ℕ → Box
  | 0 => ⟨Sc, Sc, 0, 0, Sc, Sc⟩
  | i + 1 => (box L i).step L

/-- the sign test -/
def gcheck (L : ℤ) (K : ℕ) : Bool :=
  ((List.range (K + 1)).all fun i => decide (0 < (box L i).al)) && decide ((box L (K + 1)).au < 0)

def Box.has (B : Box) (v : ℝ × ℝ × ℝ) : Prop :=
  (B.al : ℝ) ≤ Sc * v.1 ∧ Sc * v.1 ≤ (B.au : ℝ) ∧ (B.bl : ℝ) ≤ Sc * v.2.1 ∧ Sc * v.2.1 ≤ (B.bu : ℝ) ∧
    (B.el : ℝ) ≤ Sc * v.2.2 ∧ Sc * v.2.2 ≤ (B.eu : ℝ)

theorem box_sound (L : ℤ) (hL : 0 ≤ L) (c : ℝ) (hl : (L:ℝ) / (Sc:ℝ) ≤ c) (hu : c ≤ ((L + 1 : ℤ) : ℝ) / (Sc:ℝ)) (K : ℕ)
    (hpos : ∀ i ≤ K, 0 < (box L i).al) : ∀ i ≤ K + 1, (box L i).has (st c (fun _ => 0) i) := by
  have hS := Sc_pos
  have hSi : (0:ℤ) < Sc := by unfold Sc; positivity
  intro i
  induction i with
  | zero =>
    intro _
    simp only [box, st, Box.has]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  | succ i ih =>
    intro hi
    have IH := ih (by omega)
    obtain ⟨a1, a2, b1, b2, e1, e2⟩ := IH
    have hal : (0:ℝ) < ((box L i).al : ℝ) := by exact_mod_cast hpos i (by omega)
    set v := st c (fun _ => 0) i with hv
    have va : 0 < v.1 := pos_of_mul_pos_right (lt_of_lt_of_le hal a1) hS.le
    have lo : (L:ℝ) ≤ c * Sc := by rwa [div_le_iff₀ hS] at hl
    have hi' : c * Sc ≤ ((L+1 : ℤ):ℝ) := by rwa [le_div_iff₀ hS] at hu
    have Lr : (0:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
    have c0 : 0 ≤ c := le_trans (div_nonneg Lr hS.le) hl
    have f1 : (((2 * L * (box L i).al) / Sc : ℤ) : ℝ) ≤ 2 * c * (Sc * v.1) := by
      have h0 : ((2 * L * (box L i).al) / Sc) * Sc ≤ 2 * L * (box L i).al := Int.ediv_mul_le _ hSi.ne'
      have h1 : (((2 * L * (box L i).al) / Sc : ℤ) : ℝ) * (Sc:ℝ) ≤ 2 * (L:ℝ) * ((box L i).al : ℝ) := by exact_mod_cast h0
      have h2 : (L:ℝ) * ((box L i).al : ℝ) ≤ (c * Sc) * (Sc * v.1) :=
        mul_le_mul lo a1 hal.le (mul_nonneg c0 hS.le)
      refine le_of_mul_le_mul_right ?_ hS
      nlinarith
    have f2 : 2 * c * (Sc * v.1) ≤ ((-((-(2 * (L + 1) * (box L i).au)) / Sc) : ℤ) : ℝ) := by
      have h0 : ((-(2 * (L + 1) * (box L i).au)) / Sc) * Sc ≤ -(2 * (L + 1) * (box L i).au) := Int.ediv_mul_le _ hSi.ne'
      have h1 : (((-(2 * (L + 1) * (box L i).au)) / Sc : ℤ) : ℝ) * (Sc:ℝ) ≤ -(2 * ((L:ℝ) + 1) * ((box L i).au : ℝ)) := by
        exact_mod_cast h0
      have hau : (0:ℝ) ≤ Sc * v.1 := mul_nonneg hS.le va.le
      have h2 : (c * Sc) * (Sc * v.1) ≤ ((L:ℝ) + 1) * ((box L i).au : ℝ) := by
        have : c * Sc ≤ (L:ℝ) + 1 := by exact_mod_cast hi'
        exact mul_le_mul this a2 hau (by linarith)
      rw [Int.cast_neg]
      refine le_of_mul_le_mul_right ?_ hS
      nlinarith
    have s1 : (st c (fun _ => 0) (i+1)).1 = 2 * c * v.1 - v.2.2 := by simp only [st, ← hv]; ring
    have s2 : (st c (fun _ => 0) (i+1)).2.1 = v.1 := by simp only [st, ← hv]
    have s3 : (st c (fun _ => 0) (i+1)).2.2 = v.2.1 := by simp only [st, ← hv]; ring
    simp only [box, Box.step, Box.has, s1, s2, s3]
    refine ⟨?_, ?_, a1, a2, b1, b2⟩
    · rw [Int.cast_sub]
      have e : (Sc:ℝ) * (2 * c * v.1 - v.2.2) = 2 * c * (Sc * v.1) - Sc * v.2.2 := by ring
      rw [e]; linarith
    · rw [Int.cast_sub]
      have e : (Sc:ℝ) * (2 * c * v.1 - v.2.2) = 2 * c * (Sc * v.1) - Sc * v.2.2 := by ring
      rw [e]; linarith

theorem greedy_of_check (L : ℤ) (hL : 0 ≤ L) (c : ℝ) (hl : (L:ℝ) / (Sc:ℝ) ≤ c) (hu : c ≤ ((L + 1 : ℤ) : ℝ) / (Sc:ℝ)) (K : ℕ)
    (h : gcheck L K = true) : (∀ i ≤ K, 0 < gq c i) ∧ gq c (K + 1) < 0 := by
  have hS := Sc_pos
  unfold gcheck at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hpos : ∀ i ≤ K, 0 < (box L i).al := by
    intro i hi
    exact of_decide_eq_true (h1 i (List.mem_range.mpr (by omega)))
  have snd := box_sound L hL c hl hu K hpos
  constructor
  · intro i hi
    have := (snd i (by omega)).1
    have h0 : (0:ℝ) < ((box L i).al : ℝ) := by exact_mod_cast hpos i hi
    exact pos_of_mul_pos_right (lt_of_lt_of_le h0 this) hS.le
  · have := (snd (K+1) (le_refl _)).2.1
    have h0 : ((box L (K+1)).au : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h2
    unfold gq
    by_contra hc
    push_neg at hc
    have := mul_nonneg hS.le hc
    linarith

/-- the single per-`n` assembly -/
theorem thm2_of_checks (n : ℕ) (hn : 7 ≤ n) (L : ℤ) (m K : ℕ) (hm : m + 1 = n) (hL : 0 ≤ L)
    (hsl : 0 < (uInt L m).1) (hsh : (uInt (L + 1) m).1 < 0) (hg : gcheck L K = true)
    (w1 w2 : ℝ) (h3 : Real.cos (3 * Real.pi / n) ≤ w1) (h1 : w2 ≤ Real.cos (Real.pi / n))
    (hw1 : w1 < (L:ℝ) / (Sc:ℝ)) (hw2 : ((L + 1 : ℤ) : ℝ) / (Sc:ℝ) < w2) : Thm2Stmt n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨el, eu⟩ := cos_encl n hn L m hm hsl hsh w1 w2 h3 h1 hw1 hw2
  have hco : co n = Real.cos (2 * Real.pi / n) := rfl
  rw [← hco] at el eu
  obtain ⟨g1, g2⟩ := greedy_of_check L hL (co n) el eu K hg
  exact thm2_of_greedy n (by omega) K g1 g2

/-! ## coarse window bounds -/

theorem cos_up_small {x u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hux : u ≤ x) (hx : x ≤ Real.pi) : Real.cos x ≤ 1 - u ^ 2 / 2 + u ^ 4 * (5 / 96) := by
  refine le_trans (Real.cos_le_cos_of_nonneg_of_le_pi hu0 hx hux) ?_
  have h := Real.cos_bound (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
  rw [abs_le, abs_of_nonneg hu0] at h
  linarith [h.2]

theorem cos_low {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) : 1 - u ^ 2 / 2 ≤ Real.cos x := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have : x ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hx hu 2
  linarith

theorem cos_one_le : Real.cos 1 ≤ 0.5521 := by
  have h := Real.cos_bound (x := 1) (by simp)
  rw [abs_le] at h
  norm_num at h
  linarith [h.2]

theorem cos_up_big {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ Real.pi) : Real.cos x ≤ 0.5521 :=
  le_trans (Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one h2 h1) cos_one_le

theorem thm2_7 : Thm2Stmt 7 := by
  refine thm2_of_checks 7 (by norm_num) 623489801858733530525004884004 6 2 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 0.5521
  case w2 => exact 1 - (3.1416 / 7) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_big ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; linarith
    · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 7 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_8 : Thm2Stmt 8 := by
  refine thm2_of_checks 8 (by norm_num) 707106781186547524400844362104 7 2 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 0.5521
  case w2 => exact 1 - (3.1416 / 8) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_big ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; linarith
    · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 8 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_9 : Thm2Stmt 9 := by
  refine thm2_of_checks 9 (by norm_num) 766044443118978035202392650555 8 3 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 0.5521
  case w2 => exact 1 - (3.1416 / 9) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_big ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; linarith
    · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 9 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_10 : Thm2Stmt 10 := by
  refine thm2_of_checks 10 (by norm_num) 809016994374947424102293417182 9 4 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 10) ^ 2 / 2 + (9.4245 / 10) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 10) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 10 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_11 : Thm2Stmt 11 := by
  refine thm2_of_checks 11 (by norm_num) 841253532831181168861811648919 10 5 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 11) ^ 2 / 2 + (9.4245 / 11) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 11) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 11 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_12 : Thm2Stmt 12 := by
  refine thm2_of_checks 12 (by norm_num) 866025403784438646763723170752 11 6 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 12) ^ 2 / 2 + (9.4245 / 12) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 12) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 12 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_13 : Thm2Stmt 13 := by
  refine thm2_of_checks 13 (by norm_num) 885456025653209895900375522015 12 8 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 13) ^ 2 / 2 + (9.4245 / 13) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 13) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 13 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_14 : Thm2Stmt 14 := by
  refine thm2_of_checks 14 (by norm_num) 900968867902419126236102319507 13 10 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 14) ^ 2 / 2 + (9.4245 / 14) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 14) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 14 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_15 : Thm2Stmt 15 := by
  refine thm2_of_checks 15 (by norm_num) 913545457642600895502127571985 14 12 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 15) ^ 2 / 2 + (9.4245 / 15) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 15) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 15 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_16 : Thm2Stmt 16 := by
  refine thm2_of_checks 16 (by norm_num) 923879532511286756128183189396 15 16 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 16) ^ 2 / 2 + (9.4245 / 16) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 16) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 16 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_17 : Thm2Stmt 17 := by
  refine thm2_of_checks 17 (by norm_num) 932472229404355804573115891821 16 22 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 17) ^ 2 / 2 + (9.4245 / 17) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 17) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 17 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem thm2_18 : Thm2Stmt 18 := by
  refine thm2_of_checks 18 (by norm_num) 939692620785908384054109277324 17 37 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 18) ^ 2 / 2 + (9.4245 / 18) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 18) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 18 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

end Erdos634.Draft.Wk104
