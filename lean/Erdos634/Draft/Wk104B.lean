import Erdos634.Draft.Wk104A
import Erdos634.Draft.Wk104B0
import Erdos634.Draft.Wk56F

/-!
# Wk104B: the chain tiles the regular `n`-gon, 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 2.
`chain_tiles`: for `n >= 5` and a `Chain` of length `K`, the `n (K+1)` trapezoids `piece a b y i s` have disjoint interiors and their union is
`regPoly n (rad n b e K)`.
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

/-! ## a convex polygon: winding number `1` inside, `0` outside -/

theorem cross2_inner (d w : Plane) : cross2 d w = ⟪pt (- d 1) (d 0), w⟫ := by
  rw [inner_eq]
  simp [cross2, pt]
  ring

theorem windP_poly_out {M : ℕ} [NeZero M] (v : Fin M → Plane) (i : Fin M)
    (hv : ∀ j, 0 ≤ cross2 (v (i + 1) - v i) (v j - v i)) (hne : v (i + 1) - v i ≠ 0) {z : Plane}
    (hz : cross2 (v (i + 1) - v i) (z - v i) < 0) (hzE : z ∉ edgeSetP v) : windP v z = 0 := by
  set d := v (i + 1) - v i with hd
  set m : Plane := pt (- d 1) (d 0) with hm
  have key : ∀ w : Plane, cross2 d (w - v i) = ⟪m, w⟫ - ⟪m, v i⟫ := by
    intro w; rw [cross2_inner, inner_sub_right]
  have hm0 : m ≠ 0 := by
    intro h
    have h0 : m 0 = 0 := by rw [h]; rfl
    have h1 : m 1 = 0 := by rw [h]; rfl
    simp [hm, pt] at h0 h1
    apply hne
    ext k
    fin_cases k
    · simpa using h1
    · simpa using h0
  refine Erdos634.Draft.Wk49.windP_zero_out (m := m) (w := -m) (c := ⟪m, v i⟫) ?_ ?_ ?_ hzE
  · intro j
    have := hv j
    rw [key] at this; linarith
  · rw [inner_neg_right]
    have : 0 < ⟪m, m⟫ := by
      rw [real_inner_self_eq_norm_sq]
      have := norm_pos_iff.mpr hm0
      positivity
    linarith
  · have := hz
    rw [key] at this; linarith

/-! ## the trapezoid pieces -/

variable (a b y)

/-- the strict inside of link `i` in sector `s` -/
def SIn (i : ℕ) (s : Fin n) (z : Plane) : Prop :=
  let X := ⟪z - Nv n a b i (s + 1), Dv n s⟫
  let Y := ⟪z - Nv n a b i (s + 1), Pv n s⟫
  0 < Y ∧ Y < a i * si n ∧ Y * (co n / si n) < X ∧ X < y i + 2 * co n * a i - Y * (co n / si n)

variable {a b y}

theorem mem_piece (i : ℕ) (s : Fin n) (z : Plane) :
    z ∈ piece n a b y i s ↔
      (⟪z - Nv n a b i (s + 1), Dv n s⟫, ⟪z - Nv n a b i (s + 1), Pv n s⟫)
        ∈ trapCoords (co n / si n) (y i + 2 * co n * a i) (a i * si n) :=
  mem_frImg_iff (norm_Dv n s) (norm_Pv n s) (inner_DP n s) _ _

theorem SIn_open (i : ℕ) (s : Fin n) : IsOpen {z : Plane | SIn n a b y i s z} := by
  unfold SIn
  have h1 : Continuous (fun z : Plane => ⟪z - Nv n a b i (s + 1), Dv n s⟫) := by fun_prop
  have h2 : Continuous (fun z : Plane => ⟪z - Nv n a b i (s + 1), Pv n s⟫) := by fun_prop
  refine IsOpen.inter (isOpen_lt continuous_const h2) (IsOpen.inter (isOpen_lt h2 continuous_const)
    (IsOpen.inter (isOpen_lt (h2.mul continuous_const) h1) (isOpen_lt h1 ?_)))
  exact continuous_const.sub (h2.mul continuous_const)

theorem SIn_sub (i : ℕ) (s : Fin n) : {z : Plane | SIn n a b y i s z} ⊆ piece n a b y i s := by
  intro z hz
  rw [mem_piece]
  obtain ⟨h1, h2, h3, h4⟩ := hz
  exact ⟨h1.le, h2.le, h3.le, h4.le⟩

/-- frame expansion of a cross product, `(Dv, Pv)` being a positive orthonormal frame -/
theorem cross2_frame (s : Fin n) (x1 y1 : ℝ) (w : Plane) :
    cross2 (x1 • Dv n s + y1 • Pv n s) w = x1 * ⟪w, Pv n s⟫ - y1 * ⟪w, Dv n s⟫ := by
  have h := cross_DP n s
  have hf := frame_complete (norm_Dv n s) (norm_Pv n s) (inner_DP n s) w
  set X := ⟪w, Dv n s⟫
  set Y := ⟪w, Pv n s⟫
  rw [hf]
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (x1 * Y - y1 * X) * h

set_option maxHeartbeats 1600000 in
theorem windP_quad_cases (hn : 5 ≤ n) (H : Chain n a b e y K) (hc : 0 < co n) (hs : 0 < si n) (i : ℕ) (hi : i ≤ K) (s : Fin n)
    {z : Plane} (hz : GenP (verts n a b K) z) :
    (SIn n a b y i s z ∧ windP (quad n (a := a) (b := b) i s) z = 1) ∨
    (z ∉ piece n a b y i s ∧ windP (quad n (a := a) (b := b) i s) z = 0) := by
  obtain ⟨q0, q1, q2, q3⟩ := quad_frame n H i hi s
  have ha := H.apos i hi
  have hy := H.ypos i hi
  set N := Nv n a b i (s + 1) with hN
  set D := Dv n s with hD
  set P := Pv n s with hP
  set X := ⟪z - N, D⟫ with hX
  set Y := ⟪z - N, P⟫ with hY
  set A := a i * co n with hA
  set Ht := a i * si n with hHt
  set B := y i + 2 * co n * a i with hB
  have hApos : 0 < A := mul_pos ha hc
  have hHpos : 0 < Ht := mul_pos ha hs
  have hBA : B = y i + 2 * A := by rw [hB, hA]; ring
  have hyA : y i + a i * co n = y i + A := by rw [hA]
  rw [hyA] at q2
  have DD : ⟪D, D⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hD, norm_Dv]; norm_num
  have PP : ⟪P, P⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hP, norm_Pv]; norm_num
  have DP : ⟪D, P⟫ = 0 := by rw [hD, hP]; exact inner_DP n s
  have PD : ⟪P, D⟫ = 0 := by rw [real_inner_comm]; exact DP
  -- coordinates of `v - w` for two points given in the frame
  have crossf : ∀ (x1 y1 x2 y2 : ℝ) (v w : Plane), v = N + x1 • D + y1 • P → w = N + x2 • D + y2 • P →
      cross2 (v - w) (z - w) = (x1 - x2) * (Y - y2) - (y1 - y2) * (X - x2) := by
    intro x1 y1 x2 y2 v w hv hw
    have e1 : v - w = (x1 - x2) • D + (y1 - y2) • P := by rw [hv, hw]; module
    have e2 : z - w = (z - N) - (x2 • D + y2 • P) := by rw [hw]; module
    rw [e1, hD, hP, cross2_frame, ← hD, ← hP, e2]
    simp only [inner_sub_left, inner_add_left, inner_smul_left, DD, PP, DP, PD, RCLike.conj_to_real]
    rw [hX, hY]; simp only [inner_sub_left]; ring
  have c0 : quad n (a := a) (b := b) i s 0 = N + (0 : ℝ) • D + (0 : ℝ) • P := by rw [q0]; module
  have c1 : quad n (a := a) (b := b) i s 1 = N + B • D + (0 : ℝ) • P := by rw [q1]; module
  have c2 : quad n (a := a) (b := b) i s 2 = N + (y i + A) • D + Ht • P := q2
  have c3 : quad n (a := a) (b := b) i s 3 = N + A • D + Ht • P := q3
  have E0 : cross2 (quad n (a := a) (b := b) i s (0 + 1) - quad n (a := a) (b := b) i s 0) (z - quad n (a := a) (b := b) i s 0) = B * Y := by
    rw [show (0 : Fin 4) + 1 = 1 from rfl, crossf _ _ _ _ _ _ c1 c0]; ring
  have E1 : cross2 (quad n (a := a) (b := b) i s (1 + 1) - quad n (a := a) (b := b) i s 1) (z - quad n (a := a) (b := b) i s 1)
      = (-A) * Y - Ht * (X - B) := by
    rw [show (1 : Fin 4) + 1 = 2 from rfl, crossf _ _ _ _ _ _ c2 c1, hBA]; ring
  have E2 : cross2 (quad n (a := a) (b := b) i s (2 + 1) - quad n (a := a) (b := b) i s 2) (z - quad n (a := a) (b := b) i s 2)
      = (- y i) * (Y - Ht) := by
    rw [show (2 : Fin 4) + 1 = 3 from rfl, crossf _ _ _ _ _ _ c3 c2]; ring
  have E3 : cross2 (quad n (a := a) (b := b) i s (3 + 1) - quad n (a := a) (b := b) i s 3) (z - quad n (a := a) (b := b) i s 3)
      = Ht * X - A * Y := by
    rw [show (3 : Fin 4) + 1 = 0 from rfl, crossf _ _ _ _ _ _ c0 c3]; ring
  -- the vertices belong to the finite set
  have hqT : ∀ k, quad n (a := a) (b := b) i s k ∈ verts n a b K := by
    intro k
    fin_cases k
    · exact mem_N n (by omega) _
    · exact mem_V1 n (by omega) _
    · exact mem_V2 n (by omega) _
    · exact mem_V1 n (by omega) _
  have hzE : z ∉ edgeSetP (quad n (a := a) (b := b) i s) := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    exact gen_seg hz (hqT k) (hqT (k + 1)) hk
  -- the region in terms of the four crosses
  have cot_eq : co n / si n = A / Ht := by
    rw [hA, hHt, mul_div_mul_left _ _ ha.ne']
  have R1 : (Y * (co n / si n) < X) ↔ 0 < Ht * X - A * Y := by rw [cot_eq]; exact cotR1 hHpos
  have R2 : (X < B - Y * (co n / si n)) ↔ 0 < (-A) * Y - Ht * (X - B) := by rw [cot_eq]; exact cotR2 hHpos
  have R1' : (Y * (co n / si n) ≤ X) ↔ 0 ≤ Ht * X - A * Y := by rw [cot_eq]; exact cotR1' hHpos
  have R2' : (X ≤ B - Y * (co n / si n)) ↔ 0 ≤ (-A) * Y - Ht * (X - B) := by rw [cot_eq]; exact cotR2' hHpos
  have qf : ∀ k : Fin 4, quad n (a := a) (b := b) i s k = N + Xc (y i) A k • D + Yc Ht k • P := by
    intro k
    fin_cases k
    · exact c0
    · show quad n (a := a) (b := b) i s 1 = N + (y i + 2 * A) • D + (0 : ℝ) • P
      rw [← hBA]; exact c1
    · exact c2
    · exact c3
  have qq : ∀ k j : Fin 4, cross2 (quad n (a := a) (b := b) i s (k + 1) - quad n (a := a) (b := b) i s k)
      (quad n (a := a) (b := b) i s j - quad n (a := a) (b := b) i s k) = tcr (y i) A Ht k j := by
    intro k j
    have e1 : quad n (a := a) (b := b) i s (k + 1) - quad n (a := a) (b := b) i s k
        = (Xc (y i) A (k + 1) - Xc (y i) A k) • D + (Yc Ht (k + 1) - Yc Ht k) • P := by rw [qf, qf]; module
    have e2 : quad n (a := a) (b := b) i s j - quad n (a := a) (b := b) i s k
        = (Xc (y i) A j - Xc (y i) A k) • D + (Yc Ht j - Yc Ht k) • P := by rw [qf, qf]; module
    rw [e1, e2, hD, hP, cross2_frame, ← hD, ← hP]
    simp only [inner_add_left, inner_smul_left, DD, PP, DP, PD, RCLike.conj_to_real]
    unfold tcr; ring
  by_cases hmem : z ∈ piece n a b y i s
  · left
    have hm := (mem_piece n (a := a) (b := b) (y := y) i s z).mp hmem
    obtain ⟨h1, h2, h3, h4⟩ := hm
    change 0 ≤ Y at h1
    change Y ≤ Ht at h2
    change Y * (co n / si n) ≤ X at h3
    change X ≤ B - Y * (co n / si n) at h4
    have k0 : 0 ≤ B * Y := mul_nonneg (by rw [hBA]; linarith) h1
    have k1 := R2'.mp h4
    have k2 : 0 ≤ (- y i) * (Y - Ht) := by
      have : 0 ≤ y i * (Ht - Y) := mul_nonneg hy.le (by linarith)
      nlinarith
    have k3 := R1'.mp h3
    have nz : ∀ k : Fin 4, cross2 (quad n (a := a) (b := b) i s (k + 1) - quad n (a := a) (b := b) i s k) (z - quad n (a := a) (b := b) i s k) ≠ 0 := by
      intro k hk
      have hne : quad n (a := a) (b := b) i s k ≠ quad n (a := a) (b := b) i s (k + 1) := by
        intro h
        have hpos : ∀ (x1 y1 x2 y2 : ℝ) (v w : Plane), v = N + x1 • D + y1 • P → w = N + x2 • D + y2 • P → v = w → x1 = x2 ∧ y1 = y2 := by
          intro x1 y1 x2 y2 v w hv hw hvw
          have e : x1 • D + y1 • P = x2 • D + y2 • P := by
            have : N + x1 • D + y1 • P = N + x2 • D + y2 • P := by rw [← hv, ← hw, hvw]
            rw [add_assoc, add_assoc] at this
            exact add_left_cancel this
          constructor
          · have := congrArg (fun t => ⟪t, D⟫) e
            simpa only [inner_add_left, inner_smul_left, DD, PD, RCLike.conj_to_real, mul_one, mul_zero, add_zero] using this
          · have := congrArg (fun t => ⟪t, P⟫) e
            simpa only [inner_add_left, inner_smul_left, PP, DP, RCLike.conj_to_real, mul_one, mul_zero, zero_add] using this
        fin_cases k
        · have := (hpos _ _ _ _ _ _ c0 c1 h).1; rw [hBA] at this; linarith
        · have := (hpos _ _ _ _ _ _ c1 c2 h).2; linarith
        · have := (hpos _ _ _ _ _ _ c2 c3 h).1; linarith
        · have := (hpos _ _ _ _ _ _ c3 c0 h).2; linarith
      apply hz _ (hqT k) _ (hqT (k + 1))
      unfold Lset
      rw [if_neg hne]
      show oriP _ _ _ = 0
      simp only [cross2, PiLp.sub_apply] at hk
      unfold oriP; linarith
    have s0 : 0 < B * Y := lt_of_le_of_ne k0 (fun h => nz 0 (by rw [E0, ← h]))
    have s1 : 0 < (-A) * Y - Ht * (X - B) := lt_of_le_of_ne k1 (fun h => nz 1 (by rw [E1, ← h]))
    have s2 : 0 < (- y i) * (Y - Ht) := lt_of_le_of_ne k2 (fun h => nz 2 (by rw [E2, ← h]))
    have s3 : 0 < Ht * X - A * Y := lt_of_le_of_ne k3 (fun h => nz 3 (by rw [E3, ← h]))
    have hY0 : 0 < Y := by
      rcases lt_or_ge 0 Y with h | h
      · exact h
      · have : B * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by rw [hBA]; linarith) h
        linarith
    have hYH : Y < Ht := by
      rcases lt_or_ge Y Ht with h | h
      · exact h
      · have : 0 ≤ y i * (Y - Ht) := mul_nonneg hy.le (by linarith)
        nlinarith
    refine ⟨⟨hY0, hYH, R1.mpr s3, R2.mpr s1⟩, ?_⟩
    have leftpos : ∀ k : Fin 4, 0 < cross2 (quad n (a := a) (b := b) i s (k + 1) - quad n (a := a) (b := b) i s k) (z - quad n (a := a) (b := b) i s k) := by
      intro k
      fin_cases k
      · exact E0 ▸ s0
      · exact E1 ▸ s1
      · exact E2 ▸ s2
      · exact E3 ▸ s3
    have conv : ∀ k j : Fin 4, j ≠ k → j ≠ k + 1 →
        0 < cross2 (quad n (a := a) (b := b) i s (k + 1) - quad n (a := a) (b := b) i s k) (quad n (a := a) (b := b) i s j - quad n (a := a) (b := b) i s k) := by
      intro k j h1 h2
      rw [qq]
      exact tcr_pos hy hApos hHpos k j h1 h2
    let Q : ConvPoly 4 := ⟨quad n (a := a) (b := b) i s, by norm_num, conv⟩
    have := Erdos634.Draft.Wk50.windP_conv_one Q (z := z) (fun k => by
      have := leftpos k
      simp only [cross2, PiLp.sub_apply] at this
      show 0 < oriP (quad n (a := a) (b := b) i s k) (quad n (a := a) (b := b) i s (k + 1)) z
      unfold oriP; linarith)
    exact this
  · right
    refine ⟨hmem, ?_⟩
    have hout : ∃ k : Fin 4, cross2 (quad n (a := a) (b := b) i s (k + 1) - quad n (a := a) (b := b) i s k) (z - quad n (a := a) (b := b) i s k) < 0 := by
      by_contra hall
      push_neg at hall
      apply hmem
      rw [mem_piece]
      have k0 := hall 0
      have k1 := hall 1
      have k2 := hall 2
      have k3 := hall 3
      rw [E0] at k0; rw [E1] at k1; rw [E2] at k2; rw [E3] at k3
      have hB0 : 0 < B := by rw [hBA]; linarith
      have hY0 : 0 ≤ Y := by
        by_contra h
        have : B * Y < 0 := mul_neg_of_pos_of_neg hB0 (not_le.mp h)
        linarith
      have hYH : Y ≤ Ht := by
        by_contra h
        have : 0 < y i * (Y - Ht) := mul_pos hy (by linarith [not_le.mp h])
        nlinarith
      exact ⟨hY0, hYH, R1'.mpr k3, R2'.mpr k1⟩
    obtain ⟨k, hk⟩ := hout
    have vert : ∀ j : Fin 4, 0 ≤ cross2 (quad n (a := a) (b := b) i s (k + 1) - quad n (a := a) (b := b) i s k) (quad n (a := a) (b := b) i s j - quad n (a := a) (b := b) i s k) := by
      intro j
      rw [qq]
      exact tcr_nonneg hy hApos hHpos k j
    refine windP_poly_out _ k vert ?_ hk hzE
    intro h
    rw [h] at hk
    simp [cross2] at hk

end Erdos634.Draft.Wk104
