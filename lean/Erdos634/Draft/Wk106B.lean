import Erdos634.Draft.LaczFormalIIcWN36

/-!
# Wk106B: total turning of a closed polygon that becomes simple after shifting each edge to a chosen side

Step B3 of the argument about Laczkovich's Lemma 9.1 (DCG 48 (2012)).  A closed polygon with unit edge directions `u k`, lengths
`L k`, and a side `sg k = ±1` for each edge; the next edge always turns to side `sg k`.  Every edge is moved by `ε` to its side
(the corners become the intersections of the moved lines, so the edge directions do not change).  If every pair of non-adjacent
edges which meet is pulled apart by this move, the moved polygon is simple, so by the discrete Umlaufsatz of the corpus
(`WN.exterior_angle_sum_lex`) the sum of the turning angles `arg (u k / u (k-1))` is `±2π`.

Formalization debt only.  NOTE, UNAUDITED.
-/

open scoped Classical Fin.NatCast
open Complex Filter Topology
open Erdos634.Draft.LaczFormal

namespace Erdos634.Draft.LaczFormal.Wk106

/-- The planar cross product on `ℂ`. -/
def cr (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

variable {n : ℕ} [NeZero n]

/-- Displacement of the corner `k` per unit shift. -/
noncomputable def zc (u : Fin n → ℂ) (sg : Fin n → ℝ) (k : Fin n) : ℂ :=
  (cr (u (k - 1)) (u k))⁻¹ • (sg (k - 1) • u k - sg k • u (k - 1))

/-- The corner `k` of the shifted polygon. -/
noncomputable def wc (p u : Fin n → ℂ) (sg : Fin n → ℝ) (ε : ℝ) (k : Fin n) : ℂ := p k + ε • zc u sg k

/-- Standing data of the polygon. -/
structure Poly (p u : Fin n → ℂ) (sg L : Fin n → ℝ) : Prop where
  three : 3 ≤ n
  inj : Function.Injective p
  unit : ∀ k, normSq (u k) = 1
  sgn : ∀ k, sg k = 1 ∨ sg k = -1
  Lpos : ∀ k, 0 < L k
  step : ∀ k, p (k + 1) = p k + L k • u k
  turn : ∀ k, 0 < sg k * cr (u k) (u (k + 1))

variable {p u : Fin n → ℂ} {sg L : Fin n → ℝ}

theorem turn_ne (h : Poly p u sg L) (k : Fin n) : cr (u (k - 1)) (u k) ≠ 0 := by
  have := h.turn (k - 1)
  rw [sub_add_cancel] at this
  intro e
  rw [e, mul_zero] at this
  exact lt_irrefl _ this

theorem cr_zc_self (h : Poly p u sg L) (k : Fin n) : cr (u k) (zc u sg k) = sg k := by
  have hne := turn_ne h k
  have e : cr (u k) (zc u sg k) = (cr (u (k - 1)) (u k))⁻¹ * (sg k * cr (u (k - 1)) (u k)) := by
    simp only [zc, cr, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im]; ring
  rw [e]; field_simp

theorem cr_zc_prev (h : Poly p u sg L) (k : Fin n) : cr (u (k - 1)) (zc u sg k) = sg (k - 1) := by
  have hne := turn_ne h k
  have e : cr (u (k - 1)) (zc u sg k) = (cr (u (k - 1)) (u k))⁻¹ * (sg (k - 1) * cr (u (k - 1)) (u k)) := by
    simp only [zc, cr, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im]; ring
  rw [e]; field_simp

theorem cr_zc_next (h : Poly p u sg L) (k : Fin n) : cr (u k) (zc u sg (k + 1)) = sg k := by
  have := cr_zc_prev h (k + 1)
  rwa [add_sub_cancel_right] at this

/-- A vector with vanishing cross product with a unit vector is a multiple of it. -/
theorem eq_smul_of_cr {a b : ℂ} (ha : normSq a = 1) (h : cr a b = 0) : b = (a.re * b.re + a.im * b.im) • a := by
  rw [normSq_apply] at ha
  unfold cr at h
  apply Complex.ext
  · simp only [real_smul, mul_re, ofReal_re, ofReal_im]
    linear_combination (-b.re) * ha - a.im * h
  · simp only [real_smul, mul_im, ofReal_re, ofReal_im]
    linear_combination (-b.im) * ha + a.re * h

/-- Signed length of the shifted edge `k`. -/
noncomputable def Lc (u : Fin n → ℂ) (sg L : Fin n → ℝ) (ε : ℝ) (k : Fin n) : ℝ :=
  L k + ε * ((u k).re * (zc u sg (k + 1) - zc u sg k).re + (u k).im * (zc u sg (k + 1) - zc u sg k).im)

theorem wc_step (h : Poly p u sg L) (ε : ℝ) (k : Fin n) : wc p u sg ε (k + 1) = wc p u sg ε k + Lc u sg L ε k • u k := by
  have hc : cr (u k) (zc u sg (k + 1) - zc u sg k) = 0 := by
    have e : cr (u k) (zc u sg (k + 1) - zc u sg k) = cr (u k) (zc u sg (k + 1)) - cr (u k) (zc u sg k) := by
      simp only [cr, sub_re, sub_im]; ring
    rw [e, cr_zc_next h, cr_zc_self h, sub_self]
  have hz := eq_smul_of_cr (h.unit k) hc
  have : zc u sg (k + 1) = zc u sg k +
      ((u k).re * (zc u sg (k + 1) - zc u sg k).re + (u k).im * (zc u sg (k + 1) - zc u sg k).im) • u k := by
    rw [← hz]; ring
  unfold wc Lc
  rw [h.step k]
  conv_lhs => rw [this]
  simp only [real_smul, ofReal_add, ofReal_mul]; ring

theorem Lc_pos (h : Poly p u sg L) (k : Fin n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Lc u sg L ε k := by
  have hc : Continuous fun ε : ℝ => Lc u sg L ε k := by unfold Lc; fun_prop
  have : Tendsto (fun ε : ℝ => Lc u sg L ε k) (𝓝 0) (𝓝 (L k)) := by
    have h0 := hc.tendsto 0
    simpa [Lc] using h0
  exact (this.mono_left nhdsWithin_le_nhds).eventually_const_lt (h.Lpos k)

/-- Points of the shifted edge `k` lie on the shifted line. -/
theorem seg_param (h : Poly p u sg L) {ε : ℝ} {k : Fin n} {x : ℂ} (hx : x ∈ segment ℝ (wc p u sg ε k) (wc p u sg ε (k + 1))) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = wc p u sg ε k + (t * Lc u sg L ε k) • u k := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hx
  refine ⟨t, t0, t1, ?_⟩
  show wc p u sg ε k + t • (wc p u sg ε (k + 1) - wc p u sg ε k) = _
  rw [wc_step h, add_sub_cancel_left, smul_smul]

theorem line_offset (h : Poly p u sg L) {ε : ℝ} {k : Fin n} {x : ℂ} (hx : x ∈ segment ℝ (wc p u sg ε k) (wc p u sg ε (k + 1))) :
    cr (u k) (x - p k) = ε * sg k := by
  obtain ⟨t, -, -, rfl⟩ := seg_param h hx
  have e : cr (u k) (wc p u sg ε k + (t * Lc u sg L ε k) • u k - p k) = ε * cr (u k) (zc u sg k) := by
    simp only [wc, cr, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, add_re, add_im]; ring
  rw [e, cr_zc_self h]

/-- **Separation 1**: two edges on one line, moved to opposite sides of it. -/
theorem sep_opposite (h : Poly p u sg L) {j k : Fin n} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hu : u k = τ • u j)
    (hline : cr (u j) (p k - p j) = 0) (hside : τ * sg k = -sg j) {ε : ℝ} (hε : 0 < ε) :
    Disjoint (segment ℝ (wc p u sg ε j) (wc p u sg ε (j + 1))) (segment ℝ (wc p u sg ε k) (wc p u sg ε (k + 1))) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  have h1 := line_offset h hxj
  have h2 := line_offset h hxk
  have e : cr (u j) (x - p j) = cr (u j) (x - p k) + cr (u j) (p k - p j) := by
    simp only [cr, sub_re, sub_im]; ring
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have e2 : cr (u j) (x - p k) = τ * cr (u k) (x - p k) := by
    rw [hu]
    simp only [cr, real_smul, mul_re, mul_im, ofReal_re, ofReal_im]
    linear_combination (-((u j).re * (x - p k).im - (u j).im * (x - p k).re)) * hτ2
  rw [e, hline, add_zero, e2, h2] at h1
  have h3 : τ * (ε * sg k) = -(ε * sg j) := by linear_combination ε * hside
  rw [h3] at h1
  have : sg j = 0 := by
    have h4 : ε * sg j = 0 := by linarith
    exact (mul_eq_zero.mp h4).resolve_left hε.ne'
  rcases h.sgn j with s | s <;> rw [s] at this <;> norm_num at this

/-- **Separation 2**: the edge `i+1`, which starts on the line of edge `i`, against an edge `k` on that line moved to the other side. -/
theorem sep_T (h : Poly p u sg L) {i k : Fin n} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hu : u k = τ • u i)
    (hline : cr (u i) (p k - p i) = 0) (hside : τ * sg k = -sg i) {ε : ℝ} (hε : 0 < ε) (hL : 0 < Lc u sg L ε (i + 1)) :
    Disjoint (segment ℝ (wc p u sg ε (i + 1)) (wc p u sg ε (i + 1 + 1))) (segment ℝ (wc p u sg ε k) (wc p u sg ε (k + 1))) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  have h2 := line_offset h hxk
  have e : cr (u i) (x - p i) = cr (u i) (x - p k) + cr (u i) (p k - p i) := by
    simp only [cr, sub_re, sub_im]; ring
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have e2 : cr (u i) (x - p k) = τ * cr (u k) (x - p k) := by
    rw [hu]
    simp only [cr, real_smul, mul_re, mul_im, ofReal_re, ofReal_im]
    linear_combination (-((u i).re * (x - p k).im - (u i).im * (x - p k).re)) * hτ2
  have hk : cr (u i) (x - p i) = -(ε * sg i) := by
    rw [e, hline, add_zero, e2, h2]; linear_combination ε * hside
  obtain ⟨t, t0, -, rfl⟩ := seg_param h hxj
  have e3 : cr (u i) (wc p u sg ε (i + 1) + (t * Lc u sg L ε (i + 1)) • u (i + 1) - p i) =
      ε * cr (u i) (zc u sg (i + 1)) + (t * Lc u sg L ε (i + 1)) * cr (u i) (u (i + 1)) := by
    unfold wc
    rw [h.step i]
    have : cr (u i) (p i + L i • u i + ε • zc u sg (i + 1) + (t * Lc u sg L ε (i + 1)) • u (i + 1) - p i) =
        ε * cr (u i) (zc u sg (i + 1)) + (t * Lc u sg L ε (i + 1)) * cr (u i) (u (i + 1)) := by
      simp only [cr, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, add_re, add_im]; ring
    exact this
  rw [e3, cr_zc_next h] at hk
  have hs : sg i * sg i = 1 := by rcases h.sgn i with s | s <;> rw [s] <;> norm_num
  have hpos : 0 ≤ (t * Lc u sg L ε (i + 1)) * (sg i * cr (u i) (u (i + 1))) :=
    mul_nonneg (mul_nonneg t0 hL.le) (h.turn i).le
  have : sg i * (ε * sg i + t * Lc u sg L ε (i + 1) * cr (u i) (u (i + 1))) = sg i * (-(ε * sg i)) := by rw [hk]
  have h4 : ε + (t * Lc u sg L ε (i + 1)) * (sg i * cr (u i) (u (i + 1))) = -ε := by
    linear_combination this - (2 * ε) * hs
  linarith

/-- Edges which do not meet stay apart for a small shift. -/
theorem sep_far (p u : Fin n → ℂ) (sg : Fin n → ℝ) (j k : Fin n)
    (hd : Disjoint (segment ℝ (p j) (p (j + 1))) (segment ℝ (p k) (p (k + 1)))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Disjoint (segment ℝ (wc p u sg ε j) (wc p u sg ε (j + 1))) (segment ℝ (wc p u sg ε k) (wc p u sg ε (k + 1))) := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  let F : ℝ → ℝ × ℝ → ℂ := fun ε q =>
    (wc p u sg ε j + q.1 • (wc p u sg ε (j + 1) - wc p u sg ε j)) -
      (wc p u sg ε k + q.2 • (wc p u sg ε (k + 1) - wc p u sg ε k))
  have hF : Continuous fun z : ℝ × (ℝ × ℝ) => F z.1 z.2 := by
    simp only [F, wc]; fun_prop
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F ε q ≠ 0 := by
    apply IsCompact.eventually_forall_of_forall_eventually (isCompact_Icc.prod isCompact_Icc)
    intro q hq
    apply hF.continuousAt.eventually_ne
    intro h0
    have h1 : p j + q.1 • (p (j + 1) - p j) = p k + q.2 • (p (k + 1) - p k) := by
      have : F 0 q = 0 := h0
      simp only [F, wc, zero_smul, add_zero] at this
      exact sub_eq_zero.mp this
    have m1 : p j + q.1 • (p (j + 1) - p j) ∈ segment ℝ (p j) (p (j + 1)) := by
      rw [segment_eq_image']; exact ⟨q.1, hq.1, rfl⟩
    have m2 : p j + q.1 • (p (j + 1) - p j) ∈ segment ℝ (p k) (p (k + 1)) := by
      rw [h1, segment_eq_image']; exact ⟨q.2, hq.2, rfl⟩
    exact Set.disjoint_left.mp hd m1 m2
  filter_upwards [key] with ε hε
  rw [Set.disjoint_left]
  intro x hxj hxk
  rw [segment_eq_image'] at hxj hxk
  obtain ⟨s, hs, rfl⟩ := hxj
  obtain ⟨t, ht, htx⟩ := hxk
  exact hε (s, t) ⟨hs, ht⟩ (sub_eq_zero.mpr htx.symm)

/-- **B3.**  If every meeting pair of non-adjacent edges is pulled apart by the shift, the turning angles add up to `±2π`. -/
theorem total_turning (h : Poly p u sg L)
    (hcontact : ∀ j k : Fin n, j ≠ k → k ≠ j + 1 → j ≠ k + 1 →
      ¬ Disjoint (segment ℝ (p j) (p (j + 1))) (segment ℝ (p k) (p (k + 1))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Disjoint (segment ℝ (wc p u sg ε j) (wc p u sg ε (j + 1))) (segment ℝ (wc p u sg ε k) (wc p u sg ε (k + 1)))) :
    ∑ k : Fin n, arg (u k / u (k - 1)) = 2 * Real.pi ∨ ∑ k : Fin n, arg (u k / u (k - 1)) = -(2 * Real.pi) := by
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : Fin n, 0 < Lc u sg L ε k := eventually_all.2 (Lc_pos h)
  have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j k : Fin n, j ≠ k → wc p u sg ε j ≠ wc p u sg ε k := by
    refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ ne => absurd hjk ne
    have hc : Continuous fun ε : ℝ => wc p u sg ε j - wc p u sg ε k := by unfold wc; fun_prop
    have h0 : wc p u sg 0 j - wc p u sg 0 k ≠ 0 := by
      simp only [wc, zero_smul, add_zero]
      exact sub_ne_zero.2 fun e => hjk (h.inj e)
    have := (hc.continuousAt (x := 0)).eventually_ne h0
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε _ e
    exact hε (sub_eq_zero.mpr e)
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j k : Fin n, j ≠ k → k ≠ j + 1 → j ≠ k + 1 →
      Disjoint (segment ℝ (wc p u sg ε j) (wc p u sg ε (j + 1))) (segment ℝ (wc p u sg ε k) (wc p u sg ε (k + 1))) := by
    refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases hc : j ≠ k ∧ k ≠ j + 1 ∧ j ≠ k + 1
    · have : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Disjoint (segment ℝ (wc p u sg ε j) (wc p u sg ε (j + 1))) (segment ℝ (wc p u sg ε k) (wc p u sg ε (k + 1))) := by
        by_cases hd : Disjoint (segment ℝ (p j) (p (j + 1))) (segment ℝ (p k) (p (k + 1)))
        · exact sep_far p u sg j k hd
        · exact hcontact j k hc.1 hc.2.1 hc.2.2 hd
      filter_upwards [this] with ε hε _ _ _
      exact hε
    · exact Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ hc
  obtain ⟨ε, ⟨⟨hL, hinj⟩, hfar⟩⟩ := ((e1.and e2).and e3).exists
  set w := wc p u sg ε with hw
  have hwinj : Function.Injective w := by
    intro a b e
    by_contra hne
    exact hinj a b hne e
  -- adjacent edges meet only in the common corner
  have hadj : ∀ i : Fin n, ∀ x ∈ segment ℝ (w i) (w (i + 1)), x ∈ segment ℝ (w (i + 1)) (w (i + 1 + 1)) → x = w (i + 1) := by
    intro i x h1 h2
    have o2 := line_offset h h2
    have o1 := line_offset h h1
    have c1 : cr (u i) (x - w (i + 1)) = 0 := by
      have e : cr (u i) (x - w (i + 1)) = cr (u i) (x - p i) - ε * cr (u i) (zc u sg (i + 1)) := by
        rw [hw]; unfold wc
        rw [h.step i]
        simp only [cr, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, add_re, add_im]; ring
      rw [e, o1, cr_zc_next h]; ring
    have c2 : cr (u (i + 1)) (x - w (i + 1)) = 0 := by
      have e : cr (u (i + 1)) (x - w (i + 1)) = cr (u (i + 1)) (x - p (i + 1)) - ε * cr (u (i + 1)) (zc u sg (i + 1)) := by
        rw [hw]; unfold wc
        simp only [cr, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, add_re, add_im]; ring
      rw [e, o2, cr_zc_self h]; ring
    have hD : cr (u i) (u (i + 1)) ≠ 0 := by
      have := turn_ne h (i + 1)
      rwa [add_sub_cancel_right] at this
    have hz : x - w (i + 1) = 0 := by
      apply Complex.ext
      · have : (x - w (i + 1)).re * cr (u i) (u (i + 1)) = 0 := by
          unfold cr at c1 c2 ⊢
          linear_combination (u (i + 1)).re * c1 - (u i).re * c2
        simpa using (mul_eq_zero.mp this).resolve_right hD
      · have : (x - w (i + 1)).im * cr (u i) (u (i + 1)) = 0 := by
          unfold cr at c1 c2 ⊢
          linear_combination (u (i + 1)).im * c1 - (u i).im * c2
        simpa using (mul_eq_zero.mp this).resolve_right hD
    exact sub_eq_zero.mp hz
  have hs : WN.SimplePoly w := by
    intro i j hij z hz
    by_cases a : j = i + 1
    · subst a
      have := hadj i z hz.1 hz.2
      exact ⟨Or.inr this, Or.inl this⟩
    by_cases b : i = j + 1
    · subst b
      have := hadj j z hz.2 hz.1
      exact ⟨Or.inl this, Or.inr this⟩
    exact absurd hz.2 (Set.disjoint_left.mp (hfar i j hij a b) hz.1)
  obtain ⟨ρ, hρ, hsum, -⟩ := WN.exterior_angle_sum_lex hs hwinj h.three
  have hext : ∀ k : Fin n, WN.extAng w k = arg (u k / u (k - 1)) := by
    intro k
    unfold WN.extAng
    have s1 : w (k + 1) - w k = Lc u sg L ε k • u k := by rw [hw, wc_step h, add_sub_cancel_left]
    have s2 : w k - w (k - 1) = Lc u sg L ε (k - 1) • u (k - 1) := by
      have := wc_step h ε (k - 1)
      rw [sub_add_cancel] at this
      rw [hw, this, add_sub_cancel_left]
    rw [s1, s2]
    have e : (Lc u sg L ε k • u k) / (Lc u sg L ε (k - 1) • u (k - 1)) =
        ((Lc u sg L ε k / Lc u sg L ε (k - 1) : ℝ) : ℂ) * (u k / u (k - 1)) := by
      simp only [real_smul, ofReal_div]; rw [mul_div_mul_comm]
    rw [e, arg_real_mul _ (div_pos (hL k) (hL (k - 1)))]
  rw [Finset.sum_congr rfl fun k _ => hext k] at hsum
  rw [hsum]
  rcases hρ with rfl | rfl
  · left; ring
  · right; ring

end Erdos634.Draft.LaczFormal.Wk106

#print axioms Erdos634.Draft.LaczFormal.Wk106.total_turning
