-- Draft/LaczFormalBZL7o5.lean -- Case O, direction recurrence: sides w_k = l_k c exp(i Phi_k), Phi_k = sum_{j<k} (pi - theta_{j+1}), theta_j = d_j alpha + e_j pi/3.
-- exp(i Phi_k) = (-1)^k u^(-D_k) omega^(-E_k); trH acts on it by the sign (-1)^{D_k} (u -> -u, omega -> omega), on l_k c by -1.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o4

open scoped BigOperators ComplexConjugate
open Finset Real Complex

namespace Erdos634.Draft.LaczFormal.CaseO
namespace SigmaR
variable (S : SigmaR)

theorem trH_mul' {a b : ℂ} (ha : a ∈ S.GS) (hb : b ∈ S.GS) :
    S.trH ⟨a * b, S.GS.mul_mem ha hb⟩ = S.trH ⟨a, ha⟩ * S.trH ⟨b, hb⟩ := by
  have : (⟨a * b, S.GS.mul_mem ha hb⟩ : S.GS) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [this, map_mul]

theorem trH_conj {z : ℂ} (hz : z ∈ S.GS) (hz' : conj z ∈ S.GS) :
    S.trH ⟨conj z, hz'⟩ = conj (S.trH ⟨z, hz⟩) := by
  apply Complex.ext
  · simp only [trH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.conj_re]
  · simp only [trH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.conj_im]
    have : (⟨-z.im, S.K.neg_mem hz.2⟩ : S.K) = -⟨z.im, hz.2⟩ := rfl
    rw [this, map_neg]; ring

/-- eigen-vector powers: `trH v = s v` gives `trH (v^n) = s^n v^n`. -/
theorem tr_pow {v : ℂ} (hv : v ∈ S.GS) {s : ℝ} (hs : S.trH ⟨v, hv⟩ = s * v) (n : ℕ) :
    S.trH ⟨v ^ n, S.GS.pow_mem hv n⟩ = (s : ℂ) ^ n * v ^ n := by
  have : (⟨v ^ n, S.GS.pow_mem hv n⟩ : S.GS) = (⟨v, hv⟩ : S.GS) ^ n := rfl
  rw [this, map_pow, hs, mul_pow]

/-- integer powers of a unit-modulus eigen-vector. -/
theorem tr_zpow {v : ℂ} (hv : v ∈ S.GS) (hv' : conj v ∈ S.GS) (hvv : v * conj v = 1) {s : ℝ}
    (hs : S.trH ⟨v, hv⟩ = s * v) (z : ℤ) :
    ∃ h : v ^ z ∈ S.GS, S.trH ⟨v ^ z, h⟩ = (s : ℂ) ^ z.natAbs * v ^ z := by
  have hinv : v⁻¹ = conj v := inv_eq_of_mul_eq_one_right hvv
  have hs' : S.trH ⟨conj v, hv'⟩ = s * conj v := by
    rw [S.trH_conj hv hv', hs]; simp [Complex.conj_ofReal]
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · refine ⟨by simpa using S.GS.pow_mem hv m, ?_⟩
    have := S.tr_pow hv hs m
    simpa using this
  · have hm : v ^ (-(m : ℤ)) = (conj v) ^ m := by rw [zpow_neg, zpow_natCast, ← inv_pow, hinv]
    have hmem : v ^ (-(m : ℤ)) ∈ S.GS := by rw [hm]; exact S.GS.pow_mem hv' m
    refine ⟨hmem, ?_⟩
    have := S.tr_pow hv' hs' m
    simp only [hm, Int.natAbs_neg, Int.natAbs_natCast]
    exact this

end SigmaR
section Seq

noncomputable def Phi (θ : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, (π - θ (j + 1))
def Dsum (d : ℕ → ℤ) (k : ℕ) : ℤ := ∑ j ∈ range k, d (j + 1)

noncomputable def uu (α : ℝ) : ℂ := Complex.exp ((α : ℂ) * I)

theorem uu_ne (α : ℝ) : uu α ≠ 0 := Complex.exp_ne_zero _

theorem uu_conj (α : ℝ) : uu α * conj (uu α) = 1 := by
  unfold uu
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

theorem unit_form (α : ℝ) (θ : ℕ → ℝ) (d e : ℕ → ℤ) (hθ : ∀ j, θ j = d j * α + e j * (π / 3)) (k : ℕ) :
    Complex.exp ((Phi θ k : ℂ) * I) = (-1) ^ k * (uu α) ^ (-(Dsum d k)) * (uu (π / 3)) ^ (-(Dsum e k)) := by
  induction k with
  | zero => simp [Phi, Dsum]
  | succ k ih =>
    have hP : Phi θ (k + 1) = Phi θ k + (π - θ (k + 1)) := by simp only [Phi, sum_range_succ]
    have hd : Dsum d (k + 1) = Dsum d k + d (k + 1) := by simp [Dsum, sum_range_succ]
    have he : Dsum e (k + 1) = Dsum e k + e (k + 1) := by simp [Dsum, sum_range_succ]
    have step : Complex.exp (((π - θ (k + 1) : ℝ) : ℂ) * I) = -((uu α) ^ (-(d (k + 1))) * (uu (π / 3)) ^ (-(e (k + 1)))) := by
      have h1 : (((π - θ (k + 1) : ℝ) : ℂ) * I) = (π : ℂ) * I + ((-(d (k + 1)) : ℤ) : ℂ) * ((α : ℂ) * I)
          + ((-(e (k + 1)) : ℤ) : ℂ) * (((π / 3 : ℝ) : ℂ) * I) := by
        rw [hθ]; push_cast; ring
      simp only [uu]
      rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      ring
    rw [hP, hd, he]
    have : ((Phi θ k + (π - θ (k + 1)) : ℝ) : ℂ) * I = (Phi θ k : ℂ) * I + ((π - θ (k + 1) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.exp_add, ih, step, neg_add, neg_add, zpow_add₀ (uu_ne α), zpow_add₀ (uu_ne _)]
    ring

noncomputable def wseq (l : ℕ → ℕ) (c : ℝ) (θ : ℕ → ℝ) (k : ℕ) : ℂ :=
  (((l k : ℝ) * c : ℝ) : ℂ) * Complex.exp ((Phi θ k : ℂ) * I)

theorem Phi_lt {n : ℕ} (θ : ℕ → ℝ) (hθ : ∀ k, k < n → θ k < π) :
    ∀ b, b < n → ∀ a, a < b → Phi θ a < Phi θ b := by
  intro b
  induction b with
  | zero => intro _ a ha; omega
  | succ b ih =>
    intro hb a ha
    have hP : Phi θ (b + 1) = Phi θ b + (π - θ (b + 1)) := by simp only [Phi, sum_range_succ]
    have := hθ (b + 1) hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | h
    · have := ih (by omega) a h; linarith
    · subst h; linarith

theorem Phi_nonneg {n : ℕ} (θ : ℕ → ℝ) (hθ : ∀ k, k < n → θ k < π) (b : ℕ) (hb : b < n) : 0 ≤ Phi θ b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h; simp [Phi]
  · have := Phi_lt θ hθ b hb 0 h
    have h0 : Phi θ 0 = 0 := by simp [Phi]
    linarith

theorem Phi_last {n : ℕ} (hn : 3 ≤ n) (θ : ℕ → ℝ) (hsum : ∑ k ∈ range n, θ k = (n - 2) * π) :
    Phi θ (n - 1) = π + θ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := sum_range_succ' θ m
  simp only [Phi, Nat.add_sub_cancel, sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast at hsum ⊢
  linarith

theorem sorted_of_corners {n : ℕ} (hn : 3 ≤ n) (l : ℕ → ℕ) (c : ℝ) (hc : 0 < c) (hl : ∀ k, 0 < l k)
    (θ : ℕ → ℝ) (hθ0 : ∀ k, k < n → 0 < θ k ∧ θ k < π) (hsum : ∑ k ∈ range n, θ k = (n - 2) * π) :
    Sorted (fun k : Fin n => ((l k : ℝ) * c)) (fun k : Fin n => Phi θ k) (fun k : Fin n => wseq l c θ k) := by
  have hlt : ∀ k, k < n → θ k < π := fun k hk => (hθ0 k hk).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; have := hl k; positivity
  · intro k; simp [wseq, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · intro k; simp [wseq, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · intro a b hab
    exact Phi_lt θ hlt b b.2 a (by exact_mod_cast hab)
  · intro a b
    have h1 : Phi θ a ≤ Phi θ (n - 1) := by
      rcases Nat.lt_or_ge (a : ℕ) (n - 1) with h | h
      · exact (Phi_lt θ hlt (n - 1) (by omega) a h).le
      · have : (a : ℕ) = n - 1 := by omega
        rw [this]
    have h2 := Phi_last hn θ hsum
    have h3 := (hθ0 0 (by omega)).2
    have h4 := Phi_nonneg θ hlt b b.2
    linarith

end Seq

namespace SigmaR
variable (S : SigmaR)

def Eig (a s : ℂ) : Prop := ∃ h : a ∈ S.GS, S.trH ⟨a, h⟩ = s * a

theorem Eig.mul {S : SigmaR} {a b s t : ℂ} (ha : S.Eig a s) (hb : S.Eig b t) : S.Eig (a * b) (s * t) := by
  obtain ⟨h1, e1⟩ := ha; obtain ⟨h2, e2⟩ := hb
  refine ⟨S.GS.mul_mem h1 h2, ?_⟩
  rw [S.trH_mul' h1 h2, e1, e2]; ring

theorem eig_negone_pow (k : ℕ) : S.Eig ((-1 : ℂ) ^ k) 1 := by
  refine ⟨S.GS.pow_mem (S.GS.neg_mem S.GS.one_mem) k, ?_⟩
  have : (⟨(-1 : ℂ) ^ k, S.GS.pow_mem (S.GS.neg_mem S.GS.one_mem) k⟩ : S.GS) = (-1 : S.GS) ^ k := rfl
  rw [this, map_pow, map_neg, map_one]; simp

theorem eig_lc {c : ℝ} (hcK : c ∈ S.K) (hσc : S.σ ⟨c, hcK⟩ = -c) (l : ℕ) :
    S.Eig (((l : ℝ) * c : ℝ) : ℂ) (-1) := by
  have hlK : (l : ℝ) ∈ S.K := natCast_mem S.K l
  have hr : (l : ℝ) * c ∈ S.K := S.K.mul_mem hlK hcK
  have hmem : (((l : ℝ) * c : ℝ) : ℂ) ∈ S.GS := ⟨by simpa using hr, by simpa using S.K.zero_mem⟩
  refine ⟨hmem, ?_⟩
  have hσl : S.σ ⟨(l : ℝ), hlK⟩ = l := by
    have : (⟨(l : ℝ), hlK⟩ : S.K) = (l : S.K) := Subtype.ext (by simp)
    rw [this, map_natCast]
  apply Complex.ext
  · simp only [trH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
      Complex.ofReal_im, Complex.neg_im, Complex.one_im]
    rw [S.σ_mul' _ _ hlK hcK, hσl, hσc]; ring
  · simp only [trH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.ofReal_im, Complex.mul_im, Complex.neg_re, Complex.one_re,
      Complex.ofReal_re, Complex.neg_im, Complex.one_im]
    simp [S.σ_zero]

end SigmaR

theorem eig_wseq (S : SigmaR) (α : ℝ) (θ : ℕ → ℝ) (d e : ℕ → ℤ) (hθ : ∀ j, θ j = d j * α + e j * (π / 3))
    (l : ℕ → ℕ) {c : ℝ} (hcK : c ∈ S.K) (hσc : S.σ ⟨c, hcK⟩ = -c)
    (hu : uu α ∈ S.GS) (hu' : conj (uu α) ∈ S.GS) (htu : S.trH ⟨uu α, hu⟩ = ((-1 : ℝ) : ℂ) * uu α)
    (hω : uu (π / 3) ∈ S.GS) (hω' : conj (uu (π / 3)) ∈ S.GS) (htω : S.trH ⟨uu (π / 3), hω⟩ = ((1 : ℝ) : ℂ) * uu (π / 3))
    (k : ℕ) : S.Eig (wseq l c θ k) (-((-1 : ℂ) ^ (Dsum d k).natAbs)) := by
  have h1 := SigmaR.eig_lc S hcK hσc (l k)
  have h2 := SigmaR.eig_negone_pow S k
  obtain ⟨hz1, e1⟩ := S.tr_zpow hu hu' (uu_conj α) htu (-(Dsum d k))
  obtain ⟨hz2, e2⟩ := S.tr_zpow hω hω' (uu_conj _) htω (-(Dsum e k))
  have h3 : S.Eig ((uu α) ^ (-(Dsum d k))) ((-1 : ℂ) ^ (Dsum d k).natAbs) := ⟨hz1, by simpa using e1⟩
  have h4 : S.Eig ((uu (π / 3)) ^ (-(Dsum e k))) 1 := ⟨hz2, by simpa using e2⟩
  have := SigmaR.Eig.mul h1 (SigmaR.Eig.mul (SigmaR.Eig.mul h2 h3) h4)
  have hw : wseq l c θ k = (((l k : ℝ) * c : ℝ) : ℂ) * ((-1 : ℂ) ^ k * (uu α) ^ (-(Dsum d k)) * (uu (π / 3)) ^ (-(Dsum e k))) := by
    unfold wseq; rw [unit_form α θ d e hθ k]
  rw [hw]
  convert this using 1; ring


/-- sum of the corner defects vanishes (alpha irrational multiple of pi). -/
theorem sum_d_zero {n : ℕ} (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * π) (θ : ℕ → ℝ) (d e : ℕ → ℤ)
    (hθ : ∀ j, θ j = d j * α + e j * (π / 3)) (hsum : ∑ k ∈ range n, θ k = (n - 2) * π) :
    ∑ k ∈ range n, d k = 0 := by
  have h1 : (∑ k ∈ range n, θ k) = ((∑ k ∈ range n, d k : ℤ) : ℝ) * α + ((∑ k ∈ range n, e k : ℤ) : ℝ) * (π / 3) := by
    simp only [hθ, sum_add_distrib, Int.cast_sum, sum_mul]
  rw [h1] at hsum
  generalize (∑ k ∈ range n, d k : ℤ) = m at hsum ⊢
  generalize (∑ k ∈ range n, e k : ℤ) = E at hsum
  by_contra hne
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast hne
  apply hα
  refine ⟨(((n : ℚ) - 2) - (E : ℚ) / 3) / (m : ℚ), ?_⟩
  have hq : ((((n : ℚ) - 2) - (E : ℚ) / 3) / (m : ℚ) : ℚ) = (((n : ℝ) - 2) - (E : ℝ) / 3) / (m : ℝ) := by
    push_cast; ring
  rw [hq]
  field_simp
  linarith

theorem caseO_even {n : ℕ} (hn : 3 ≤ n) (S : SigmaR) (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * π)
    (θ : ℕ → ℝ) (d e : ℕ → ℤ) (hθ : ∀ j, θ j = d j * α + e j * (π / 3))
    (hθ0 : ∀ k, k < n → 0 < θ k ∧ θ k < π) (hsum : ∑ k ∈ range n, θ k = (n - 2) * π)
    (l : ℕ → ℕ) (hl : ∀ k, 0 < l k) {c : ℝ} (hc : 0 < c) (hcK : c ∈ S.K) (hσc : S.σ ⟨c, hcK⟩ = -c)
    (hu : uu α ∈ S.GS) (hu' : conj (uu α) ∈ S.GS) (htu : S.trH ⟨uu α, hu⟩ = ((-1 : ℝ) : ℂ) * uu α)
    (hω : uu (π / 3) ∈ S.GS) (hω' : conj (uu (π / 3)) ∈ S.GS) (htω : S.trH ⟨uu (π / 3), hω⟩ = ((1 : ℝ) : ℂ) * uu (π / 3))
    (hclose : ∑ k : Fin n, wseq l c θ k = 0)
    (harea : ∀ h : Sh (fun k : Fin n => wseq l c θ k) ∈ S.K,
      S.σ ⟨Sh (fun k : Fin n => wseq l c θ k), h⟩ = S.δ * Sh (fun k : Fin n => wseq l c θ k)) :
    ∀ k, k < n → Even (d k) := by
  set w : Fin n → ℂ := fun k => wseq l c θ k with hwdef
  have hS := sorted_of_corners hn l c hc hl θ hθ0 hsum
  have heig : ∀ k : Fin n, S.Eig (w k) (-((-1 : ℂ) ^ (Dsum d k).natAbs)) :=
    fun k => eig_wseq S α θ d e hθ l hcK hσc hu hu' htu hω hω' htω k
  have hw : ∀ k, w k ∈ S.GS := fun k => (heig k).1
  let ε : Fin n → Bool := fun k => decide (Odd (Dsum d k).natAbs)
  have hεσ : ∀ k, S.trH ⟨w k, hw k⟩ = signed ε w k := by
    intro k
    have h := (heig k).2
    unfold signed
    rcases Nat.even_or_odd (Dsum d k).natAbs with hev | hod
    · have : ε k = false := decide_eq_false (Nat.not_odd_iff_even.2 hev)
      rw [if_neg (by simp [this]), h, hev.neg_one_pow]; ring
    · have : ε k = true := decide_eq_true hod
      rw [if_pos this, h, hod.neg_one_pow]; ring
  -- closure of the two classes
  have hP0 : ∑ k, w k = 0 := hclose
  have hsig : ∑ k, signed ε w k = 0 := by
    have : ∑ k, S.trH ⟨w k, hw k⟩ = 0 := by
      have e1 : (∑ k, (⟨w k, hw k⟩ : S.GS)) = 0 := Subtype.ext (by simpa [hP0] using map_sum S.GS.subtype (fun k => (⟨w k, hw k⟩ : S.GS)) univ)
      rw [← map_sum, e1, map_zero]
    simpa [hεσ] using this
  have hsplit : ∀ k, signed ε w k = (if ε k = true then w k else 0) - (if ε k = false then w k else 0) := by
    intro k; unfold signed; rcases h : ε k <;> simp [h]
  have hsplit2 : ∀ k, w k = (if ε k = true then w k else 0) + (if ε k = false then w k else 0) := by
    intro k; rcases h : ε k <;> simp [h]
  have hA : ∑ k, (if ε k = true then w k else 0) - ∑ k, (if ε k = false then w k else 0) = 0 := by
    rw [← sum_sub_distrib]; simpa [← hsplit] using hsig
  have hB : ∑ k, (if ε k = true then w k else 0) + ∑ k, (if ε k = false then w k else 0) = 0 := by
    rw [← sum_add_distrib]
    calc _ = ∑ k, w k := sum_congr rfl (fun k _ => (hsplit2 k).symm)
      _ = 0 := hP0
  have hP : ∑ k, (if ε k = true then w k else 0) = 0 := by linear_combination (hA + hB) / 2
  have hN : ∑ k, (if ε k = false then w k else 0) = 0 := by linear_combination (hB - hA) / 2
  -- nonparallel
  have hnp : ∃ a b, tt w a b ≠ 0 := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    rw [tt_formula hS]
    have h1 := hS.hr ⟨0, by omega⟩
    have h2 := hS.hr ⟨1, by omega⟩
    have hθ1 := hθ0 1 (by omega)
    have : Real.sin (Phi θ 1 - Phi θ 0) > 0 := by
      have : Phi θ 1 - Phi θ 0 = π - θ 1 := by simp [Phi]
      rw [this]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    simp only
    positivity
  -- D_0 = 0 so class false is nonempty; if class true were nonempty we get a contradiction
  have h0 : ε ⟨0, by omega⟩ = false := decide_eq_false (by simp [Dsum])
  have hall : ∀ k : Fin n, ε k = false := by
    intro k
    by_contra hk
    have hk' : ε k = true := by simpa using hk
    exact caseO_sigmaR S hS ε hP hN ⟨k, hk'⟩ ⟨⟨0, by omega⟩, h0⟩ hnp hw hεσ harea
  have hDeven : ∀ k, k < n → Even (Dsum d k).natAbs := by
    intro k hk
    exact Nat.not_odd_iff_even.1 (of_decide_eq_false (hall ⟨k, hk⟩))
  have hDe : ∀ k, k < n → Even (Dsum d k) := fun k hk => by
    have := hDeven k hk; rwa [Int.natAbs_even] at this
  have hs0 := sum_d_zero (n := n) α hα θ d e hθ hsum
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · -- d 0 = - Dsum d (n-1)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := sum_range_succ' d m
    have h2 : Dsum d m = ∑ j ∈ range m, d (j + 1) := rfl
    have : d 0 = -Dsum d m := by rw [h2]; linarith
    rw [this]; exact (hDe m (by omega)).neg
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : Dsum d (m + 1) = Dsum d m + d (m + 1) := by simp [Dsum, sum_range_succ]
    have e1 := hDe (m + 1) hk
    have e2 := hDe m (by omega)
    have : d (m + 1) = Dsum d (m + 1) - Dsum d m := by linarith
    rw [this]; exact e1.sub e2

#print axioms Erdos634.Draft.LaczFormal.CaseO.caseO_even

end Erdos634.Draft.LaczFormal.CaseO
