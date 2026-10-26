import Mathlib
import Erdos634.Draft.BRPFW4Bridge7
import Erdos634.BaseBetaE1

/-!
# BRPF W4, S7 (module R): redundant hypotheses of printed Lemmas 32/33, and the interior-vertex tile-count arithmetic

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemmas 32, 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `alphaT_irrational`: for EVERY `1 <= m < k` the angle `alpha` of the tile `(km, k^2-m^2, k^2)` is not a rational multiple of `pi` (`sin (alpha/2) = m/(2k)`, Niven): so the hypothesis "`alpha/pi` irrational" of Lemmas 32, 33 is
  REDUNDANT.  `printedL33_noIrr` is `printedL33` without it; `printedL32_noIrrRS` is `printedL32` without it and without the hypothesis `r < s` (for `s <= r` the second conjunct of the conclusion is empty).
* `interior_vertex_counts`, `interior_vertex_even`, `five_tile_vertex_forced`: at an interior vertex the tile counts `(a,b,c,d)` (angles `alpha, beta, gamma, pi`) are `(0,1,3,0), (2,2,2,0), (4,3,1,0), (6,4,0,0), (1,1,1,1),
  (3,2,0,1), (0,0,0,2)`; the number of tiles at an interior vertex is EVEN, so a vertex has never exactly five tiles; the five tiles of `sector_dichotomyG` (alpha once, beta twice, gamma twice) force the `(2,2,2,0)` vertex with SIX tiles,
  the sixth showing `alpha`.  (This does NOT exclude the `BEastG` alternative: the sixth tile is either `U` or the mirror tile, both show `alpha`.)
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7R
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun
set_option maxHeartbeats 800000

/-! ## (1) `alpha` is irrational for EVERY tile `(km, k^2-m^2, k^2)`, `1 <= m < k`: the hypothesis `alpha/pi irrational` of Lemmas 32-34 is redundant -/

theorem modelAlpha_eq (e f : ℝ) (he : 0 < e) (hef : e < f) :
    Erdos634.BaseBetaTargetCoord.modelAlpha e f = 2 * Real.arcsin (e / (2 * f)) := by
  have hf : 0 < f := lt_trans he hef
  set s := e / (2 * f) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 / 2 := by rw [hs, div_lt_iff₀ (by positivity)]; linarith
  have hasin0 : 0 < Real.arcsin s := Real.arcsin_pos.mpr hs0
  have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (by linarith) (by linarith)
  have hasin : Real.arcsin s < Real.pi / 6 := by
    by_contra h
    rw [not_lt] at h
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two s) h
    rw [hsin, Real.sin_pi_div_six] at this
    linarith
  have hcosb : Erdos634.BaseBetaTargetCoord.baseLen e f / (2 * f ^ 3) = 3 * s - 4 * s ^ 3 := by
    unfold Erdos634.BaseBetaTargetCoord.baseLen Erdos634.BaseBetaTargetCoord.Nq; rw [hs]; field_simp; ring
  have h3 : Real.sin (3 * Real.arcsin s) = 3 * s - 4 * s ^ 3 := by
    rw [Real.sin_three_mul, hsin]
  have hpi := Real.pi_pos
  have hbeta : Erdos634.BaseBetaTargetCoord.modelBeta e f = Real.pi / 2 - 3 * Real.arcsin s := by
    have hb0 : 0 ≤ Erdos634.BaseBetaTargetCoord.modelBeta e f := Real.arccos_nonneg _
    have hbpi : Erdos634.BaseBetaTargetCoord.modelBeta e f ≤ Real.pi := Real.arccos_le_pi _
    have hc : Real.cos (Erdos634.BaseBetaTargetCoord.modelBeta e f) = 3 * s - 4 * s ^ 3 := by
      unfold Erdos634.BaseBetaTargetCoord.modelBeta
      rw [Real.cos_arccos, hcosb]
      · rw [hcosb]; nlinarith [mul_pos hs0 hs0, mul_pos (mul_pos hs0 hs0) hs0]
      · rw [hcosb]; nlinarith [sq_nonneg (1 - 2 * s), hs0]
    have hc2 : Real.cos (Real.pi / 2 - 3 * Real.arcsin s) = 3 * s - 4 * s ^ 3 := by
      rw [Real.cos_pi_div_two_sub, h3]
    exact Real.injOn_cos ⟨hb0, hbpi⟩ ⟨by linarith, by linarith⟩ (hc.trans hc2.symm)
  unfold Erdos634.BaseBetaTargetCoord.modelAlpha
  rw [hbeta]; ring

/-- the tile angle `alpha` of `(km, k^2-m^2, k^2)` is NOT a rational multiple of `pi`, for every `1 <= m < k` -/
theorem alphaT_irrational (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) : ¬ ∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  apply Erdos634.BaseBetaE1.tile_alpha_irrational m k hm hmk
  have : alphaT m k = 2 * Real.arcsin ((m : ℝ) / (2 * (k : ℝ))) := modelAlpha_eq (m : ℝ) (k : ℝ) hm' hmk'
  rw [this, show 2 * Real.arcsin ((m : ℝ) / (2 * (k : ℝ))) / 2 = Real.arcsin ((m : ℝ) / (2 * (k : ℝ))) by ring]
  have hk : (0 : ℝ) < k := lt_trans hm' hmk'
  apply Real.sin_arcsin
  · have : (0 : ℝ) < (m : ℝ) / (2 * (k : ℝ)) := by positivity
    linarith
  · rw [div_le_one (by positivity)]; linarith

/-! ## (2) Strengthened printed Lemma 33: the irrationality hypothesis is dropped -/

def PrintedL33_noIrr : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 → ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    ∀ (t0 : Fin N) (X Y : Plane) (d : ℝ), 0 < d →
      HasV D t0 U X Y → X = U + d • j0 → 0 < cross j0 (Y - U) →
      (dist X U = (m : ℝ) * k ∨ dist X U = (k : ℝ) ^ 2) → False

/-- **Printed Lemma 33 without the hypothesis `alpha/pi` irrational** (redundant: `alphaT_irrational`). -/
theorem printedL33_noIrr : PrintedL33_noIrr := by
  intro N D k m U e j0 n hm1 hmk hco hS hnoG he hj hside hn1 hrun hnk hstop ht1
  exact printedL33 N D k m U e j0 n hm1 hmk hco hS (alphaT_irrational m k hm1 hmk) hnoG he hj hside hn1 hrun hnk hstop ht1

/-! ## (3) Strengthened printed Lemma 32: no `alpha` irrationality hypothesis, no `r < s` hypothesis -/

def PrintedL32_noIrrRS : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n s r : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 → ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    1 ≤ r → s ≤ n →
    ¬ (Trap D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) s r ∧
       ∃ i0 : ℕ, i0 < s - r ∧ EastB D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) r i0)

/-- if `s <= r` the second conjunct of the conclusion of Lemma 32 is empty (`i0 < s - r = 0`): the hypothesis `r < s` is REDUNDANT; and `alpha` irrationality is redundant. -/
theorem printedL32_noIrrRS : PrintedL32_noIrrRS := by
  intro N D k m U e j0 n s r hm1 hmk hco hS hnoG he hj hside hn1 hrun hnk hstop ht1 hr1 hsn
  by_cases hrs : r < s
  · exact printedL32 N D k m U e j0 n s r hm1 hmk hco hS (alphaT_irrational m k hm1 hmk) hnoG he hj hside hn1 hrun hnk hstop ht1 hr1 hrs hsn
  · rintro ⟨-, i0, hi0, -⟩
    omega

/-! ## (4) Interior-vertex tile-count arithmetic for the tile with `gamma = 2 alpha + beta`

A vertex of a dissection by the tile `(alpha, beta, gamma)` (`3 alpha + 2 beta = pi`, `gamma = 2 alpha + beta`, `alpha / pi` irrational) at which `a` tiles show `alpha`, `b` show `beta`, `c` show `gamma` and `d`
show a straight angle `pi` and the angles sum to `2 pi`: the counts are among `(0,1,3,0), (2,2,2,0), (4,3,1,0), (6,4,0,0), (1,1,1,1), (3,2,0,1), (0,0,0,2)`.  In particular the number of tiles at an interior vertex is EVEN
(4, 6, 8, 10 or 2): there is no interior vertex with exactly five tiles.  A vertex with the five tiles of `sector_dichotomyG` (angles `beta, gamma, alpha, gamma, beta`: `a >= 1, b >= 2, c >= 2`) is forced to be the
`(2,2,2,0)` vertex: it has exactly SIX tiles and the sixth shows `alpha`. -/

theorem interior_vertex_counts {α β γ : ℝ} (h3 : 3 * α + 2 * β = Real.pi) (hγ : γ = 2 * α + β)
    (hirr : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (a b c d : ℕ)
    (hsum : (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) * γ + (d : ℝ) * Real.pi = 2 * Real.pi) :
    2 * a + c = 3 * b ∧ b + c + 2 * d = 4 := by
  have hβ : β = (Real.pi - 3 * α) / 2 := by linarith
  rw [hγ, hβ] at hsum
  have hX : ((2 * (a + 2 * c) - 3 * (b + c) : ℤ) : ℝ) * α = ((4 - (b + c) - 2 * d : ℤ) : ℝ) * Real.pi := by
    push_cast; linarith
  have hX0 : (2 * (a + 2 * c) - 3 * (b + c) : ℤ) = 0 := by
    by_contra hne
    apply hirr
    refine ⟨((4 - (b + c) - 2 * d : ℤ) : ℚ) / ((2 * (a + 2 * c) - 3 * (b + c) : ℤ) : ℚ), ?_⟩
    have hne' : (((2 * (a + 2 * c) - 3 * (b + c) : ℤ) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast at hne' hX ⊢
    field_simp at hX ⊢
    linarith
  rw [hX0] at hX
  have hY : ((4 - (b + c) - 2 * d : ℤ) : ℝ) = 0 := by
    have : ((4 - (b + c) - 2 * d : ℤ) : ℝ) * Real.pi = 0 := by simpa using hX.symm
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h Real.pi_ne_zero
  have hY' : (4 - (b + c) - 2 * d : ℤ) = 0 := by exact_mod_cast hY
  omega

theorem interior_vertex_even {α β γ : ℝ} (h3 : 3 * α + 2 * β = Real.pi) (hγ : γ = 2 * α + β)
    (hirr : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (a b c d : ℕ)
    (hsum : (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) * γ + (d : ℝ) * Real.pi = 2 * Real.pi) :
    Even (a + b + c + d) ∧ a + b + c + d ≠ 5 := by
  obtain ⟨h1, h2⟩ := interior_vertex_counts h3 hγ hirr a b c d hsum
  refine ⟨⟨(a + b + c + d) / 2, by omega⟩, by omega⟩

/-- the vertex with the five tiles of `sector_dichotomyG` (`alpha` once, `beta` twice, `gamma` twice) is the `(2,2,2,0)` vertex: SIX tiles, the sixth shows `alpha` -/
theorem five_tile_vertex_forced {α β γ : ℝ} (h3 : 3 * α + 2 * β = Real.pi) (hγ : γ = 2 * α + β)
    (hirr : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (a b c d : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hsum : (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) * γ + (d : ℝ) * Real.pi = 2 * Real.pi) :
    a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 0 := by
  obtain ⟨h1, h2⟩ := interior_vertex_counts h3 hγ hirr a b c d hsum
  omega

end Erdos634.Draft.BRPFW4S7R

#print axioms Erdos634.Draft.BRPFW4S7R.printedL33_noIrr
#print axioms Erdos634.Draft.BRPFW4S7R.printedL32_noIrrRS
#print axioms Erdos634.Draft.BRPFW4S7R.interior_vertex_counts
#print axioms Erdos634.Draft.BRPFW4S7R.five_tile_vertex_forced
