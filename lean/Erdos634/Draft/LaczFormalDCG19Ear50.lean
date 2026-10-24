-- Draft/LaczFormalDCG19Ear50.lean -- STEP V (main, complex layer): `lexmin_wind` -- see Ear49 for the statement and proof idea.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear49

open scoped Classical Fin.NatCast
open Complex Filter Topology

namespace Erdos634.Draft.LaczFormal.WN

variable {n : ℕ} [NeZero n]

theorem fin_add_one_val' (hn : 2 ≤ n) (i : Fin n) : (i + 1).val = (i.val + 1) % n := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]

theorem fin_add_one_ne (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h2 := congrArg Fin.val h
  rw [fin_add_one_val' hn] at h2
  have := i.isLt
  by_cases hh : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hh] at h2; omega
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self] at h2; omega

theorem lexmin_wind (q : Fin n → ℂ) (hs : SimplePoly q) (hinj : Function.Injective q) (hn : 3 ≤ n) (i : Fin n)
    (hlex : ∀ j, (q i).re < (q j).re ∨ ((q i).re = (q j).re ∧ (q i).im ≤ (q j).im))
    (hA : 0 < crs (q (i + 1) - q i) (q (i - 1) - q i)) :
    ∃ z, z ∉ edgeSet q ∧ wind q z = 1 := by
  have hn2 : 2 ≤ n := by omega
  set v := q i with hv
  set b := q (i + 1) with hb
  set a := q (i - 1) with ha
  set d := b - v with hd
  have hre : ∀ j, v.re ≤ (q j).re := fun j => by rcases hlex j with h | ⟨h, _⟩ <;> linarith
  have hi1 : i + 1 ≠ i := fin_add_one_ne hn2 i
  have hd0 : d ≠ 0 := fun h => hi1 (hinj (sub_eq_zero.mp h))
  have hdre : 0 < d.re := by
    rcases hlex (i + 1) with h | ⟨h, h'⟩
    · show 0 < (b - v).re; simp only [Complex.sub_re]; linarith
    · exfalso
      have hdre0 : d.re = 0 := by show (b - v).re = 0; simp only [Complex.sub_re]; linarith
      have hdim : 0 < d.im := by
        rcases lt_or_eq_of_le (show 0 ≤ d.im by show 0 ≤ (b - v).im; simp only [Complex.sub_im]; linarith) with h | h
        · exact h
        · exfalso; apply hd0; apply Complex.ext <;> simp [hdre0, ← h]
      have hax : 0 ≤ (a - v).re := by simp only [Complex.sub_re]; linarith [hre (i - 1)]
      unfold crs at hA
      rw [hdre0] at hA
      nlinarith
  -- positive distance to the non-incident edges
  set E' : Set ℂ := ⋃ (j : Fin n) (_ : j ≠ i ∧ j ≠ i - 1), segment ℝ (q j) (q (j + 1)) with hE'
  have hE'c : IsClosed E' := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => isClosed_segment' _ _
  have hvE' : v ∉ E' := by
    intro hmem
    obtain ⟨j, hj, hjm⟩ := Set.mem_iUnion₂.mp hmem
    have := hs i j (Ne.symm hj.1) v ⟨left_mem_segment ℝ _ _, hjm⟩
    rcases this.2 with h | h
    · exact hj.1 (hinj h.symm)
    · apply hj.2
      have : j + 1 = i := hinj h.symm
      rw [← this]; simp
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hE'c.isOpen_compl v hvE'
  have hfar : ∀ y ∈ E', ρ ≤ ‖y - v‖ := by
    intro y hy
    by_contra hlt; push_neg at hlt
    exact hball (show y ∈ Metric.ball v ρ by rw [Metric.mem_ball, dist_eq_norm]; exact hlt) hy
  -- direction of the ray
  set K : ℝ := |d.im| / d.re + 1 with hK
  have hKpos : 0 < K := by positivity
  set nv : ℂ := ((-1 : ℝ) : ℂ) + ((-K : ℝ) : ℂ) * I with hnv
  have hnv0 : nv ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hnv] at this
  have hcn : crs d nv < 0 := by
    have hKd : K * d.re = |d.im| + d.re := by rw [hK]; field_simp
    have : crs d nv = -K * d.re + d.im := by
      unfold crs; simp [hnv, Complex.mul_re, Complex.mul_im]; ring
    rw [this]; nlinarith [le_abs_self d.im]
  set M : ℝ := 1 + ‖nv‖ with hM
  have hMpos : 0 < M := by positivity
  set s : ℝ := min (1 / 2) (ρ / (8 * M * (‖d‖ + 1))) with hs_def
  have hdn : 0 ≤ ‖d‖ := norm_nonneg d
  have hspos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsd : s * (‖d‖ + 1) ≤ ρ / (8 * M) := by
    have h1 : s ≤ ρ / (8 * M * (‖d‖ + 1)) := min_le_right _ _
    calc s * (‖d‖ + 1) ≤ ρ / (8 * M * (‖d‖ + 1)) * (‖d‖ + 1) := by gcongr
      _ = ρ / (8 * M) := by field_simp
  -- incident edge facts
  have hcA : 0 < crs d (a - v) := by
    have : crs d (a - v) = crs (b - v) (a - v) := rfl
    exact hA
  have hother : ∀ j, j ≠ i → sidePt v b s 0 ∉ segment ℝ (q j) (q (j + 1)) := by
    intro j hj hmem
    have hpt : sidePt v b s 0 = v + (s : ℂ) * d := by unfold sidePt; simp [hd]
    by_cases hj1 : j = i - 1
    · subst hj1
      have e : q (i - 1 + 1) = v := by rw [sub_add_cancel]
      rw [e, segment_eq_image'] at hmem
      obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := hmem
      have hy : (v + (s : ℂ) * d) - v = ((1 - θ : ℝ) : ℂ) * (a - v) := by
        rw [hpt] at hθ
        have : v + (s : ℂ) * d = a + (θ : ℂ) * (v - a) := by rw [← hθ]; simp [Complex.real_smul]; rfl
        rw [this]; push_cast; ring
      have := congrArg (crs d) hy
      rw [crs_real_mul] at this
      have h2 : crs d ((s : ℂ) * d) = 0 := by rw [crs_real_mul, crs_self]; ring
      have h3 : crs d ((v + (s : ℂ) * d) - v) = 0 := by rw [add_sub_cancel_left]; exact h2
      rw [h3] at this
      have hθ1 : θ = 1 := by
        rcases mul_eq_zero.mp this.symm with h | h
        · linarith
        · exact absurd h hcA.ne'
      have : v + (s : ℂ) * d = v := by
        rw [hpt] at hθ; rw [← hθ, hθ1]; simp
      have h4 : (s : ℂ) * d = 0 := by simpa using this
      rcases mul_eq_zero.mp h4 with h | h
      · exact hspos.ne' (by exact_mod_cast h)
      · exact hd0 h
    · have hmemE : sidePt v b s 0 ∈ E' := Set.mem_iUnion₂.mpr ⟨j, ⟨hj, hj1⟩, hmem⟩
      have := hfar _ hmemE
      have h5 : ‖sidePt v b s 0 - v‖ = s * ‖d‖ := by
        have : sidePt v b s 0 - v = (s : ℂ) * d := by unfold sidePt; simp [hd]
        rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hspos.le]
      rw [h5] at this
      have : s * ‖d‖ < ρ / (8 * M) := by nlinarith [hsd]
      have h6 : ρ / (8 * M) ≤ ρ := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ M := by rw [hM]; linarith [norm_nonneg nv]
        nlinarith
      linarith
  have hjump := wind_jump q i hd0 hspos hs1 hother
  obtain ⟨t, ⟨hL, hRn, hrel⟩, ht⟩ := (hjump.and (Ioo_mem_nhdsGT hspos)).exists
  set R := sidePt v b s (-t) with hR
  have ht0 : 0 < t := ht.1
  have hts : t < s := ht.2
  have hRv : R - v = (s : ℂ) * d + ((-t : ℝ) : ℂ) * I * d := by unfold sidePt at hR; rw [hR]; simp [hd]; ring
  have hRnorm : ‖R - v‖ ≤ 2 * s * ‖d‖ := by
    rw [hRv]
    calc ‖(s : ℂ) * d + ((-t : ℝ) : ℂ) * I * d‖ ≤ ‖(s : ℂ) * d‖ + ‖((-t : ℝ) : ℂ) * I * d‖ := norm_add_le _ _
      _ = s * ‖d‖ + t * ‖d‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg hspos.le,
          Real.norm_eq_abs, abs_neg, abs_of_pos ht0]; ring
      _ ≤ 2 * s * ‖d‖ := by nlinarith
  have hRsmall : M * ‖R - v‖ < ρ := by
    have h1 : M * (2 * s * ‖d‖) ≤ M * (2 * (ρ / (8 * M))) := by
      have : s * ‖d‖ ≤ ρ / (8 * M) := by nlinarith [hsd]
      nlinarith
    have h2 : M * (2 * (ρ / (8 * M))) = ρ / 4 := by field_simp; ring
    calc M * ‖R - v‖ ≤ M * (2 * s * ‖d‖) := by gcongr
      _ ≤ ρ / 4 := by linarith
      _ < ρ := by linarith
  have hray : ∀ τ : ℝ, 0 ≤ τ → R + (τ : ℂ) * nv ∉ edgeSet q := by
    intro τ hτ hmem
    set y := R + (τ : ℂ) * nv with hy
    have hyv : y - v = (R - v) + (τ : ℂ) * nv := by rw [hy]; ring
    have hcr : crs d (y - v) < 0 := by
      rw [hyv, crs_add, hRv, crs_add, crs_real_mul, crs_self, mul_comm ((-t : ℝ) : ℂ) I, mul_assoc]
      rw [show ((-t : ℝ) : ℂ) * d = ((-t : ℝ) : ℂ) * d from rfl]
      have : crs d (I * (((-t : ℝ) : ℂ) * d)) = -t * (d.re ^ 2 + d.im ^ 2) := by
        have e : I * (((-t : ℝ) : ℂ) * d) = ((-t : ℝ) : ℂ) * (I * d) := by ring
        rw [e, crs_real_mul, crs_I]
      have h2 : crs d ((τ : ℂ) * nv) = τ * crs d nv := crs_real_mul τ d nv
      rw [this, h2]
      have hpos : 0 < d.re ^ 2 + d.im ^ 2 := by positivity
      nlinarith [mul_nonneg hτ (neg_nonneg.mpr hcn.le), mul_pos ht0 hpos]
    have hyre : v.re ≤ y.re := re_ge_of_mem_edge q v.re hre hmem
    have hyR : y.re = R.re - τ := by
      rw [hy]; simp [hnv, Complex.mul_re]; ring
    have hτle : τ ≤ ‖R - v‖ := by
      have : τ ≤ R.re - v.re := by linarith
      have h2 : (R - v).re ≤ ‖R - v‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      simp only [Complex.sub_re] at h2
      linarith
    have hynorm : ‖y - v‖ < ρ := by
      rw [hyv]
      calc ‖(R - v) + (τ : ℂ) * nv‖ ≤ ‖R - v‖ + τ * ‖nv‖ := by
            calc _ ≤ ‖R - v‖ + ‖(τ : ℂ) * nv‖ := norm_add_le _ _
              _ = ‖R - v‖ + τ * ‖nv‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
        _ ≤ ‖R - v‖ + ‖R - v‖ * ‖nv‖ := by nlinarith [norm_nonneg nv]
        _ = M * ‖R - v‖ := by rw [hM]; ring
        _ < ρ := hRsmall
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    by_cases hji : j = i
    · subst hji
      rw [segment_eq_image'] at hj
      obtain ⟨θ, _, hθ⟩ := hj
      have : y - v = (θ : ℂ) * d := by rw [← hθ]; simp [hd, hb, hv]
      rw [this, crs_real_mul, crs_self] at hcr; simp at hcr
    by_cases hji1 : j = i - 1
    · subst hji1
      have e : q (i - 1 + 1) = v := by rw [sub_add_cancel]
      rw [e, segment_eq_image'] at hj
      obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := hj
      have : y - v = ((1 - θ : ℝ) : ℂ) * (a - v) := by
        rw [← hθ]; push_cast; simp [Complex.real_smul]; ring
      rw [this, crs_real_mul] at hcr
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) hcA.le]
    · have hyE : y ∈ E' := Set.mem_iUnion₂.mpr ⟨j, ⟨hji, hji1⟩, hj⟩
      have := hfar y hyE
      linarith
  have hwR : wind q R = 0 := wind_zero_of_ray q R nv hnv0 hray
  refine ⟨sidePt v b s t, hL, ?_⟩
  rw [hrel, hwR]; norm_num

end Erdos634.Draft.LaczFormal.WN

#print axioms Erdos634.Draft.LaczFormal.WN.lexmin_wind
