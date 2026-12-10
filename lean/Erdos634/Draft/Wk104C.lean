import Erdos634.Draft.Wk104B

/-!
# Wk104C: `chain_tiles`, 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 2.
-/

namespace Erdos634.Draft.Wk104

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.LaczFormal.Thm21 (ConvPoly cross2)
open Erdos634.Draft.Wk27L12Core (GenP Lset segment_sub_Lset exists_generic generic_dense)
open Erdos634.Draft.Wk38 Erdos634.Draft.Wk56

variable (n : ℕ) [NeZero n] {a b e y : ℕ → ℝ} {K : ℕ}

theorem al_pos : 0 < al n := by
  have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold al
  have := Real.pi_pos
  positivity

theorem al_mul : al n * n = 2 * Real.pi := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold al; field_simp

theorem al_lt (hn : 5 ≤ n) : al n < Real.pi / 2 := by
  have h5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  have := al_mul n
  have := al_pos n
  have := Real.pi_pos
  nlinarith

theorem co_pos (hn : 5 ≤ n) : 0 < co n := by
  have := al_pos n
  have := al_lt n hn
  have := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem si_pos (hn : 5 ≤ n) : 0 < si n := by
  have := al_pos n
  have := al_lt n hn
  have := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (al_pos n) (by linarith)

theorem co_lt_one (hn : 5 ≤ n) : co n < 1 := by
  have h := co_si n
  have := si_pos n hn
  have := co_pos n hn
  nlinarith

/-- the apothem of the final polygon -/
noncomputable def rad (b e : ℕ → ℝ) (K : ℕ) : ℝ := (b (K + 1) + e (K + 1)) * si n / (2 * (1 - co n))

/-- the side length of the final polygon -/
def sideS (b e : ℕ → ℝ) (K : ℕ) : ℝ := b (K + 1) + e (K + 1)

theorem sideS_pos (H : Chain n a b e y K) : 0 < sideS b e K := by
  unfold sideS
  rw [H.rb K (le_refl _), H.re K (le_refl _)]
  have h1 := H.apos K (le_refl _)
  have h2 := H.ypos K (le_refl _)
  have h3 : 0 ≤ b K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, H.b0]
    · obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
      rw [H.rb m (by omega)]
      exact (H.apos m (by omega)).le
  linarith

theorem inner_DD (s : Fin n) : ⟪Dv n s, Dv n s⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_Dv]; norm_num
theorem inner_PP (s : Fin n) : ⟪Pv n s, Pv n s⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_Pv]; norm_num
theorem inner_PD (s : Fin n) : ⟪Pv n s, Dv n s⟫ = 0 := by
  rw [real_inner_comm]; exact inner_DP n s

theorem frame_coeff (s : Fin n) {x1 y1 x2 y2 : ℝ} (h : x1 • Dv n s + y1 • Pv n s = x2 • Dv n s + y2 • Pv n s) :
    x1 = x2 ∧ y1 = y2 := by
  constructor
  · have := congrArg (fun t => ⟪t, Dv n s⟫) h
    simpa only [inner_add_left, inner_smul_left, inner_DD, inner_PD, RCLike.conj_to_real, mul_one, mul_zero, add_zero] using this
  · have := congrArg (fun t => ⟪t, Pv n s⟫) h
    simpa only [inner_add_left, inner_smul_left, inner_PP, inner_DP, RCLike.conj_to_real, mul_one, mul_zero, zero_add] using this

theorem Vf_formula (hn : 5 ≤ n) (H : Chain n a b e y K) (s : Fin n) :
    Vf n a b K s = (sideS b e K / 2) • Dv n s + (rad n b e K) • Pv n s := by
  have hs := si_pos n hn
  have hc1 : 1 - co n ≠ 0 := by have := co_lt_one n hn; intro h; linarith
  have hcs := co_si n
  set p0 := (Nco n a b (K + 1)).1 with hp0
  set q0 := (Nco n a b (K + 1)).2 with hq0
  have hV : Vf n a b K s = (p0 - b (K + 1) * co n) • Dv n s + (q0 + b (K + 1) * si n) • Pv n s := by
    show Nv n a b (K + 1) s + a (K + 1) • Dv n s + b (K + 1) • Bv n s = _
    rw [H.close]
    unfold Nv Bv
    module
  have h3 := inv3 n H (K + 1) (le_refl _) s
  change Nv n a b (K + 1) (s + 1) = Vf n a b K s - e (K + 1) • Dv n s at h3
  rw [hV] at h3
  unfold Nv at h3
  rw [← hp0, ← hq0, Dv_succ, Pv_succ] at h3
  have h4 : (p0 * co n - q0 * si n) • Dv n s + (p0 * si n + q0 * co n) • Pv n s
      = (p0 - b (K + 1) * co n - e (K + 1)) • Dv n s + (q0 + b (K + 1) * si n) • Pv n s := by
    have e1 : (p0 * co n - q0 * si n) • Dv n s + (p0 * si n + q0 * co n) • Pv n s
        = p0 • (co n • Dv n s + si n • Pv n s) + q0 • ((- si n) • Dv n s + co n • Pv n s) := by module
    rw [e1, h3]; module
  obtain ⟨E1, E2⟩ := frame_coeff n s h4
  have Q : 2 * (1 - co n) * q0 = si n * (e (K + 1) - b (K + 1) + 2 * b (K + 1) * co n) := by
    linear_combination (-(si n)) * E1 + (co n - 1) * E2 + (-(q0) + b (K+1) * si n * 0 - b (K+1) * 0) * hcs - (b (K+1)) * 0 * hcs
  have P : p0 * si n = q0 * (1 - co n) + b (K + 1) * si n := by linear_combination E2
  have X : p0 - b (K + 1) * co n = sideS b e K / 2 := by
    have : si n * (2 * (p0 - b (K + 1) * co n) - sideS b e K) = 0 := by
      unfold sideS
      linear_combination 2 * P + Q
    have h0 := (mul_eq_zero.mp this).resolve_left hs.ne'
    linarith
  have Y : q0 + b (K + 1) * si n = rad n b e K := by
    unfold rad
    rw [eq_div_iff (mul_ne_zero two_ne_zero hc1)]
    linear_combination Q
  rw [hV, X, Y]

theorem Vf_diff (H : Chain n a b e y K) (s : Fin n) : Vf n a b K (s + 1) - Vf n a b K s = (- sideS b e K) • Dv n s := by
  have h3 := inv3 n H (K + 1) (le_refl _) s
  have h1 : Vf n a b K (s + 1) = Nv n a b (K + 1) (s + 1) + b (K + 1) • Bv n (s + 1) := by
    show Nv n a b (K + 1) (s + 1) + a (K + 1) • Dv n (s + 1) + b (K + 1) • Bv n (s + 1) = _
    rw [H.close]; module
  rw [h1, h3, Bv_succ]
  unfold Vf sideS
  module

theorem inner_DjPi (i j : Fin n) : ⟪Dv n j, Pv n i⟫ = Real.sin ((j.val : ℝ) * al n - (i.val : ℝ) * al n) := by
  unfold Dv Pv
  rw [inner_U]
  rw [show (j.val : ℝ) * al n + al n - Real.pi / 2 - ((i.val : ℝ) * al n + al n)
    = ((j.val : ℝ) * al n - (i.val : ℝ) * al n) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]

theorem inner_PjPi (i j : Fin n) : ⟪Pv n j, Pv n i⟫ = Real.cos ((j.val : ℝ) * al n - (i.val : ℝ) * al n) := by
  unfold Pv
  rw [inner_U]
  congr 1; ring

theorem angle_diff (i j : Fin n) : ∃ m : ℤ, (j.val : ℝ) * al n - (i.val : ℝ) * al n = ((j - i : Fin n).val : ℝ) * al n + m * (2 * Real.pi) := by
  have h : (j - i : Fin n) + i = j := sub_add_cancel j i
  have h1 : (j.val) = ((j - i : Fin n).val + i.val) % n := by
    conv_lhs => rw [← h]
    rw [Fin.val_add]
  have h2 := Nat.mod_add_div ((j - i : Fin n).val + i.val) n
  rw [← h1] at h2
  refine ⟨-((((j - i : Fin n).val + i.val) / n : ℕ) : ℤ), ?_⟩
  have h3 : (j.val : ℝ) = ((j - i : Fin n).val : ℝ) + i.val - n * ((((j - i : Fin n).val + i.val) / n : ℕ) : ℝ) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h2
    push_cast at this ⊢
    linarith
  rw [h3, Int.cast_neg, Int.cast_natCast, ← al_mul n]
  ring

/-- the vertex `j` lies strictly inside the half-plane of side `i` unless it is one of its ends -/
theorem Vf_inner (hn : 5 ≤ n) (H : Chain n a b e y K) (i j : Fin n) :
    ⟪Vf n a b K j, Pv n i⟫ ≤ rad n b e K ∧ (j ≠ i → j ≠ i + 1 → ⟪Vf n a b K j, Pv n i⟫ < rad n b e K) := by
  have hα := al_pos n
  have hα2 := al_lt n hn
  have hpi := Real.pi_pos
  have hS := sideS_pos n H
  set S := sideS b e K with hSd
  set h := al n / 2 with hh
  have hsh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi (by rw [hh]; linarith) (by rw [hh]; linarith)
  have hco : co n = 1 - 2 * Real.sin h ^ 2 := by
    unfold co
    have : al n = 2 * h := by rw [hh]; ring
    rw [this, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq h; linarith
  have hsi : si n = 2 * Real.sin h * Real.cos h := by
    unfold si
    have : al n = 2 * h := by rw [hh]; ring
    rw [this, Real.sin_two_mul]
  have hrad : rad n b e K = S / (2 * Real.sin h) * Real.cos h := by
    unfold rad
    rw [show b (K+1) + e (K+1) = S from rfl, hco, hsi]
    have := hsh.ne'
    field_simp
    ring
  obtain ⟨m, hm⟩ := angle_diff n i j
  set k := (j - i : Fin n).val with hk
  have val : ⟪Vf n a b K j, Pv n i⟫ = S / (2 * Real.sin h) * Real.cos ((k : ℝ) * al n - h) := by
    rw [Vf_formula n hn H j, inner_add_left, inner_smul_left, inner_smul_left, inner_DjPi, inner_PjPi, hm,
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    simp only [RCLike.conj_to_real]
    rw [hrad, Real.cos_sub, ← hSd]
    have := hsh.ne'
    field_simp
    ring
  have hfac : 0 < S / (2 * Real.sin h) := div_pos hS (by positivity)
  have hkn : k < n := (j - i : Fin n).isLt
  have strict : 2 ≤ k → Real.cos ((k : ℝ) * al n - h) < Real.cos h := by
    intro h2
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast h2
    have hk1 : (k:ℝ) + 1 ≤ n := by exact_mod_cast hkn
    have hmul := al_mul n
    have lo : h < (k : ℝ) * al n - h := by rw [hh]; nlinarith
    have hi : (k : ℝ) * al n - h < 2 * Real.pi - h := by
      rw [hh]
      have : (k:ℝ) * al n ≤ ((n:ℝ) - 1) * al n := mul_le_mul_of_nonneg_right (by linarith) hα.le
      nlinarith
    have h0 : 0 ≤ h := by rw [hh]; linarith
    rcases le_total ((k : ℝ) * al n - h) Real.pi with c1 | c1
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 c1 lo
    · have : Real.cos ((k : ℝ) * al n - h) = Real.cos (2 * Real.pi - ((k : ℝ) * al n - h)) := by
        rw [Real.cos_two_pi_sub]
      rw [this]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
  have small : k ≤ 1 → Real.cos ((k : ℝ) * al n - h) = Real.cos h := by
    intro h1
    interval_cases k
    · simp
    · congr 1; rw [hh]; push_cast; ring
  constructor
  · rw [val, hrad]
    refine mul_le_mul_of_nonneg_left ?_ hfac.le
    rcases le_or_gt k 1 with c | c
    · exact (small c).le
    · exact (strict c).le
  · intro h1 h2
    rw [val, hrad]
    refine mul_lt_mul_of_pos_left (strict ?_) hfac
    by_contra hc
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with c | c
    · apply h1
      have : (j - i : Fin n) = 0 := Fin.ext (by rw [← hk, c]; rfl)
      exact sub_eq_zero.mp this
    · apply h2
      have : (j - i : Fin n) = 1 := by
        apply Fin.ext
        rw [← hk, c, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [← this]; abel

theorem Vf_cross (hn : 5 ≤ n) (H : Chain n a b e y K) (i : Fin n) (x : Plane) :
    cross2 (Vf n a b K (i + 1) - Vf n a b K i) (x - Vf n a b K i) = sideS b e K * (rad n b e K - ⟪x, Pv n i⟫) := by
  rw [Vf_diff n H]
  have : (- sideS b e K) • Dv n i = (- sideS b e K) • Dv n i + (0:ℝ) • Pv n i := by module
  rw [this, cross2_frame, inner_sub_left]
  have h1 : ⟪Vf n a b K i, Pv n i⟫ = rad n b e K := by
    rw [Vf_formula n hn H, inner_add_left, inner_smul_left, inner_smul_left, inner_DP, inner_PP]
    simp
  rw [h1]; ring

theorem Pv_wvec (i : Fin n) : Pv n i = wvec n ((i + 1 : Fin n).val) := by
  obtain ⟨k, hk⟩ := val_succ_angle n i
  have e1 : 2 * Real.pi * (((i + 1 : Fin n).val : ℕ) : ℝ) / n = (i.val : ℝ) * al n + al n + k * (2 * Real.pi) := by
    rw [← hk]; unfold al; ring
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, Pv0, wvec_zero]
    rw [e1, Real.cos_add_int_mul_two_pi]
  · simp only [Fin.mk_one, Pv1, wvec_one]
    rw [e1, Real.sin_add_int_mul_two_pi]

theorem mem_regPoly_P (ρ : ℝ) (z : Plane) : z ∈ regPoly n ρ ↔ ∀ i : Fin n, ⟪z, Pv n i⟫ ≤ ρ := by
  constructor
  · intro h i
    rw [real_inner_comm, Pv_wvec]
    exact h (i + 1)
  · intro h k
    have := h (k - 1)
    rw [real_inner_comm, Pv_wvec, sub_add_cancel] at this
    exact this

theorem rad_pos (hn : 5 ≤ n) (H : Chain n a b e y K) : 0 < rad n b e K := by
  unfold rad
  have := co_lt_one n hn
  exact div_pos (mul_pos (sideS_pos n H) (si_pos n hn)) (by linarith)

theorem windP_R (hn : 5 ≤ n) (H : Chain n a b e y K) {z : Plane} (hz : GenP (verts n a b K) z) :
    ((∀ i : Fin n, ⟪z, Pv n i⟫ < rad n b e K) ∧ windP (Vf n a b K) z = 1) ∨
    (z ∉ regPoly n (rad n b e K) ∧ windP (Vf n a b K) z = 0) := by
  have hS := sideS_pos n H
  have hV : ∀ s, Vf n a b K s ∈ verts n a b K := fun s => mem_V2 n (le_refl _) s
  have hzE : z ∉ edgeSetP (Vf n a b K) := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    exact gen_seg hz (hV k) (hV (k + 1)) hk
  have hne : ∀ i : Fin n, Vf n a b K (i + 1) - Vf n a b K i ≠ 0 := by
    intro i h
    rw [Vf_diff n H] at h
    rcases smul_eq_zero.mp h with h' | h'
    · linarith
    · have := norm_Dv n i
      rw [h'] at this; simp at this
  by_cases hm : z ∈ regPoly n (rad n b e K)
  · left
    rw [mem_regPoly_P] at hm
    have strict : ∀ i : Fin n, ⟪z, Pv n i⟫ < rad n b e K := by
      intro i
      refine lt_of_le_of_ne (hm i) (fun heq => ?_)
      have h0 : cross2 (Vf n a b K (i + 1) - Vf n a b K i) (z - Vf n a b K i) = 0 := by
        rw [Vf_cross n hn H, heq]; ring
      have hne' : Vf n a b K i ≠ Vf n a b K (i + 1) := fun h => hne i (by rw [← h, sub_self])
      apply hz _ (hV i) _ (hV (i + 1))
      unfold Lset
      rw [if_neg hne']
      show oriP _ _ _ = 0
      simp only [cross2, PiLp.sub_apply] at h0
      unfold oriP; linarith
    refine ⟨strict, ?_⟩
    have conv : ∀ i j : Fin n, j ≠ i → j ≠ i + 1 → 0 < cross2 (Vf n a b K (i + 1) - Vf n a b K i) (Vf n a b K j - Vf n a b K i) := by
      intro i j h1 h2
      rw [Vf_cross n hn H]
      exact mul_pos hS (sub_pos.mpr ((Vf_inner n hn H i j).2 h1 h2))
    let Q : ConvPoly n := ⟨Vf n a b K, by omega, conv⟩
    refine Erdos634.Draft.Wk50.windP_conv_one Q (z := z) (fun i => ?_)
    have h1 : 0 < cross2 (Vf n a b K (i + 1) - Vf n a b K i) (z - Vf n a b K i) := by
      rw [Vf_cross n hn H]
      exact mul_pos hS (sub_pos.mpr (strict i))
    simp only [cross2, PiLp.sub_apply] at h1
    show 0 < oriP (Vf n a b K i) (Vf n a b K (i + 1)) z
    unfold oriP; linarith
  · right
    refine ⟨hm, ?_⟩
    rw [mem_regPoly_P] at hm
    push_neg at hm
    obtain ⟨i, hi⟩ := hm
    refine windP_poly_out _ i ?_ (hne i) ?_ hzE
    · intro j
      rw [Vf_cross n hn H]
      exact mul_nonneg hS.le (sub_nonneg.mpr (Vf_inner n hn H i j).1)
    · rw [Vf_cross n hn H]
      exact mul_neg_of_pos_of_neg hS (by linarith)

theorem regPoly_isClosed (ρ : ℝ) : IsClosed (regPoly n ρ) := by
  unfold regPoly
  simp only [Set.setOf_forall]
  exact isClosed_iInter (fun k => isClosed_le (by fun_prop) continuous_const)

theorem regPoly_isConvex (ρ : ℝ) : Convex ℝ (regPoly n ρ) := by
  unfold regPoly
  simp only [Set.setOf_forall]
  refine convex_iInter (fun k => ?_)
  exact convex_halfSpace_le ((innerSL ℝ (wvec n k)).toLinearMap.isLinear) ρ

theorem regPoly_zero_int {ρ : ℝ} (hρ : 0 < ρ) : (interior (regPoly n ρ)).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_interior]
  refine ⟨Metric.ball 0 ρ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hρ⟩
  intro z hz k
  have h1 : ‖wvec n k‖ = 1 := by
    have : wvec n k = U (2 * Real.pi * (k.val : ℕ) / n) := by
      ext j; fin_cases j <;> simp [wvec, U, pt]
    rw [this, norm_U]
  have h2 := real_inner_le_norm (wvec n k) z
  rw [h1, one_mul] at h2
  have : ‖z‖ < ρ := by simpa using hz
  linarith

/-- **The chain tiles the regular `n`-gon.** -/
theorem chain_tiles (hn : 5 ≤ n) (H : Chain n a b e y K) :
    (⋃ p : Fin (K + 1) × Fin n, piece n a b y p.1.val p.2) = regPoly n (rad n b e K) ∧
    (∀ p q : Fin (K + 1) × Fin n, p ≠ q → Disjoint (interior (piece n a b y p.1.val p.2)) (interior (piece n a b y q.1.val q.2))) ∧
    (∀ p : Fin (K + 1) × Fin n, (interior (piece n a b y p.1.val p.2)).Nonempty) := by
  have hc := co_pos n hn
  have hs := si_pos n hn
  have hiK : ∀ p : Fin (K + 1) × Fin n, p.1.val ≤ K := fun p => Nat.lt_succ_iff.mp p.1.isLt
  set R := regPoly n (rad n b e K) with hR
  set Pc : Fin (K + 1) × Fin n → Set Plane := fun p => piece n a b y p.1.val p.2 with hPc
  set w : Fin (K + 1) × Fin n → Plane → ℝ := fun p z => windP (quad n (a := a) (b := b) p.1.val p.2) z with hw
  -- values of the winding numbers at generic points
  have wc : ∀ p z, GenP (verts n a b K) z → (z ∈ Pc p ∧ w p z = 1) ∨ (z ∉ Pc p ∧ w p z = 0) := by
    intro p z hz
    rcases windP_quad_cases n hn H hc hs p.1.val (hiK p) p.2 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨SIn_sub n p.1.val p.2 h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have wnn : ∀ p z, GenP (verts n a b K) z → 0 ≤ w p z := by
    intro p z hz
    rcases wc p z hz with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; norm_num
  have wR : ∀ z, GenP (verts n a b K) z → windP (Vf n a b K) z ≤ 1 := by
    intro z hz
    rcases windP_R n hn H hz with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; norm_num
  have hsum : ∀ z, GenP (verts n a b K) z → windP (Vf n a b K) z = ∑ p, w p z := fun z hz => wind_identity n H hz
  have one_of_mem : ∀ p z, GenP (verts n a b K) z → z ∈ Pc p → w p z = 1 := by
    intro p z hz hm
    rcases wc p z hz with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hm h
  -- nonempty interiors
  have hint : ∀ p, (interior (Pc p)).Nonempty := by
    intro p
    have ha := H.apos p.1.val (hiK p)
    have hy := H.ypos p.1.val (hiK p)
    set i := p.1.val with hi
    set s := p.2 with hs'
    set z0 : Plane := Nv n a b i (s + 1) + ((y i + 2 * co n * a i) / 2) • Dv n s + (a i * si n / 2) • Pv n s with hz0
    have e : z0 - Nv n a b i (s + 1) = ((y i + 2 * co n * a i) / 2) • Dv n s + (a i * si n / 2) • Pv n s := by
      rw [hz0]; abel
    have eX : ⟪z0 - Nv n a b i (s + 1), Dv n s⟫ = (y i + 2 * co n * a i) / 2 := by
      rw [e, inner_add_left, inner_smul_left, inner_smul_left, inner_DD, inner_PD]; simp
    have eY : ⟪z0 - Nv n a b i (s + 1), Pv n s⟫ = a i * si n / 2 := by
      rw [e, inner_add_left, inner_smul_left, inner_smul_left, inner_DP, inner_PP]; simp
    have hin : SIn n a b y i s z0 := by
      unfold SIn
      dsimp only
      rw [eX, eY]
      have hHt : 0 < a i * si n := mul_pos ha hs
      have ecot : a i * si n / 2 * (co n / si n) = a i * co n / 2 := by
        have := hs.ne'
        field_simp
      rw [ecot]
      have : 0 < a i * co n := mul_pos ha hc
      refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
    exact ⟨z0, interior_maximal (SIn_sub n i s) (SIn_open n i s) hin⟩
  have hcc : ∀ p, IsClosed (Pc p) ∧ Convex ℝ (Pc p) := by
    intro p
    have ha := H.apos p.1.val (hiK p)
    have hcot : 0 ≤ co n / si n := (div_pos hc hs).le
    have hHt : 0 ≤ a p.1.val * si n := (mul_pos ha hs).le
    exact ⟨frImg_closed _ _ _ (trapCoords_compact hcot hHt),
      frImg_convex (norm_Dv n _) (norm_Pv n _) (inner_DP n _) (trapCoords_convex _ _ _)⟩
  -- disjointness
  have hdis : ∀ p q, p ≠ q → Disjoint (interior (Pc p)) (interior (Pc q)) := by
    intro p q hpq
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨z, hzO, hzG⟩ := exists_generic (verts n a b K) (isOpen_interior.inter isOpen_interior)
      (Set.nonempty_iff_ne_empty.mpr hne)
    have h1 := one_of_mem p z hzG (interior_subset hzO.1)
    have h2 := one_of_mem q z hzG (interior_subset hzO.2)
    have h3 : ∑ r ∈ ({p, q} : Finset _), w r z ≤ ∑ r, w r z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => wnn r z hzG)
    rw [Finset.sum_pair hpq, h1, h2, ← hsum z hzG] at h3
    have := wR z hzG
    linarith
  have hsub : ∀ p, Pc p ⊆ R := by
    intro p
    have h1 : interior (Pc p) ⊆ R := by
      have hd := generic_dense (verts n a b K)
      refine (hd.open_subset_closure_inter isOpen_interior).trans ?_
      refine closure_minimal ?_ (regPoly_isClosed n _)
      rintro z ⟨hzI, hzG⟩
      have h1 := one_of_mem p z hzG (interior_subset hzI)
      have h3 : w p z ≤ ∑ r, w r z := Finset.single_le_sum (fun r _ => wnn r z hzG) (Finset.mem_univ p)
      rw [h1, ← hsum z hzG] at h3
      rcases windP_R n hn H hzG with ⟨h, -⟩ | ⟨-, h⟩
      · exact (mem_regPoly_P n _ z).mpr (fun i => (h i).le)
      · rw [h] at h3; linarith
    have h2 : closure (interior (Pc p)) = Pc p := by
      rw [(hcc p).2.closure_interior_eq_closure_of_nonempty_interior (hint p), (hcc p).1.closure_eq]
    rw [← h2]
    exact closure_minimal h1 (regPoly_isClosed n _)
  refine ⟨Set.Subset.antisymm (Set.iUnion_subset hsub) ?_, hdis, hint⟩
  have hU : IsClosed (⋃ p, Pc p) := isClosed_iUnion_of_finite (fun p => (hcc p).1)
  have h2 : closure (interior R) = R := by
    rw [(regPoly_isConvex n _).closure_interior_eq_closure_of_nonempty_interior (regPoly_zero_int n (rad_pos n hn H)),
      (regPoly_isClosed n _).closure_eq]
  rw [← h2]
  refine closure_minimal ?_ hU
  have hd := generic_dense (verts n a b K)
  refine (hd.open_subset_closure_inter isOpen_interior).trans ?_
  refine closure_minimal ?_ hU
  rintro z ⟨hzI, hzG⟩
  have hzR : z ∈ R := interior_subset hzI
  rcases windP_R n hn H hzG with ⟨-, h⟩ | ⟨h, -⟩
  · rw [hsum z hzG] at h
    by_contra hno
    have : ∑ p, w p z = 0 := by
      refine Finset.sum_eq_zero (fun p _ => ?_)
      rcases wc p z hzG with ⟨hm, -⟩ | ⟨-, h0⟩
      · exact absurd (Set.mem_iUnion.mpr ⟨p, hm⟩) hno
      · exact h0
    rw [this] at h; norm_num at h
  · exact absurd hzR h

end Erdos634.Draft.Wk104
