import Mathlib
import Erdos634.Draft.BeesonRowSect10
import Erdos634.Draft.BeesonColoringCor7
import Erdos634.Draft.BeesonColoringCor7Iff
import Erdos634.Draft.BeesonColoringWitness77
import Erdos634.Draft.LaczFormal51Lemma1

/-!
# Beeson (arXiv 1206.2229 v4) Theorem 15, Corollaries 6, 7: discharging the hypothesis "alpha is not in Q pi"

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 1, Thm 15, Cor 6, Cor 7), Beeson-Rosu, Beeson-Zhang,
Zhang, Laczkovich (Discrete Math. 140 (1995) Thm 5.1, 5.3; DCG 48 (2012)), Paliy.  Formalization debt, not progress on the /goal.

The earlier Lean rows `thm15_only_if`, `cor7_only_if`, `cor6_M` took the bare hypothesis `alpha not in Q pi` ("Lemma 1
analogue").  Here it is removed:
* `cor6_M_unc`, `cor6_M_exists_unc`, `thm15_converse_M_unc`: for the integer tile `(a,b,c)`, `a^2 + c b = c^2`, `cos alpha = (b+c)/(2c)`,
  `0 < b < c` forces `1/2 < cos alpha < 1`, so Niven (`BeesonRow.lemma27_h1`) gives `alpha not in Q pi` outright.
* `thm15_only_if_ns`, `cor7_only_if_ns`: for a general tile the hypothesis becomes Beeson's printed hypothesis of Lemma 1,
  "the target is not similar to the tile" (`not Triple3 (2 alpha) alpha (2 beta) alpha beta (2 alpha + beta)`), and Lemma 1 is the
  Lean theorem `BeesonH1.lemma1_unconditional` (Laczkovich Thm 5.1, unconditional).  `nonsim_of_irr` shows this is implied by
  `alpha not in Q pi`, so these are strictly stronger than the earlier forms.  Witnesses: 77-tiling, tile (2,3,4).
-/

namespace Erdos634.Draft.BeesonMap19a

open Erdos634.Geometry Erdos634.BeesonColoring Erdos634.BeesonColoring.Cor6M Erdos634.BeesonColoring.Cor7

/-- the integer tile `(a,b,c)`, `a^2 + cb = c^2`, `a > 0`, has `alpha = arccos((b+c)/(2c))` not in `Q pi` (Niven). -/
theorem tile_alpha_irr (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a * a + c * b = c * c) :
    ¬ ∃ r : ℚ, Real.arccos (((b : ℝ) + c) / (2 * c)) = (r : ℝ) * Real.pi := by
  have hbc : b < c := by
    by_contra hh
    push_neg at hh
    have : c * c ≤ c * b := Nat.mul_le_mul_left c hh
    nlinarith
  have hc : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have h1 : (-1 : ℝ) ≤ ((b : ℝ) + c) / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : ((b : ℝ) + c) / (2 * c) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  exact Erdos634.BeesonRow.lemma27_h1 b c hb hbc _ (Real.cos_arccos h1 h2) (Real.arccos_nonneg _) (Real.arccos_le_pi _)

/-- **Beeson Cor 6 (M-form), no `alpha` hypothesis.** -/
theorem cor6_M_unc {N : ℕ} (a b c L : ℕ) (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (h : a * a + c * b = c * c)
    (hN : N = L * L * ((b + c) * (b + 2 * c)))
    (D : CongruentDissection N)
    (m01 : dist (D.model.pts 0) (D.model.pts 1) ^ 2 = (c : ℝ) ^ 2)
    (m02 : dist (D.model.pts 0) (D.model.pts 2) ^ 2 = (b : ℝ) ^ 2)
    (m12 : dist (D.model.pts 1) (D.model.pts 2) ^ 2 = (a : ℝ) ^ 2)
    (t01 : dist (D.target.pts 0) (D.target.pts 1) ^ 2 = ((L * c ^ 2 : ℕ) : ℝ) ^ 2)
    (t02 : dist (D.target.pts 0) (D.target.pts 2) ^ 2 = ((L * b * (b + 2 * c) : ℕ) : ℝ) ^ 2)
    (t12 : dist (D.target.pts 1) (D.target.pts 2) ^ 2 = ((L * c * (b + c) : ℕ) : ℝ) ^ 2) :
    ∃ M : ℤ, M = (L : ℤ) * (b + c - a) ∧ 0 < M ∧
      (2 * Real.sin (Real.arccos (((b : ℝ) + c) / (2 * c)) / 2) : ℝ) = (a : ℝ) / c :=
  cor6_M a b c L ha hb hL h hN (tile_alpha_irr a b c ha hb h) D m01 m02 m12 t01 t02 t12

/-- **Beeson Cor 6 existence with `M`, no `alpha` hypothesis.** -/
theorem cor6_M_exists_unc (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a * a + c * b = c * c)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) :
    ∃ L : ℕ, 0 < L ∧ ∃ (T : Tri) (E : CongruentDissection (L * L * ((b + c) * (b + 2 * c)))),
      E.model = T ∧ ∃ M : ℤ, M = (L : ℤ) * (b + c - a) ∧ 0 < M := by
  obtain ⟨L, hL, T, E, hE, -, -, -, -, -, -, M, hM, hMp⟩ :=
    cor6_M_exists a b c ha hb h hg (tile_alpha_irr a b c ha hb h)
  exact ⟨L, hL, T, E, hE, M, hM, hMp⟩

/-- witness (all hypotheses hold): tile (2,3,4). -/
theorem cor6_M_exists_unc_wit_234 :
    ∃ L : ℕ, 0 < L ∧ ∃ (T : Tri) (E : CongruentDissection (L * L * ((3 + 4) * (3 + 2 * 4)))),
      E.model = T ∧ ∃ M : ℤ, M = (L : ℤ) * (3 + 4 - 2) ∧ 0 < M :=
  cor6_M_exists_unc 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Thm 15 converse with `M`, no `alpha` hypothesis.** -/
theorem thm15_converse_M_unc (a b c t : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (h : a * a + c * b = c * c)
    (hcb : c < 2 * b) :
    ∃ (T : Tri) (E : CongruentDissection (t * t * ((Nat.lcm a c / c) * (Nat.lcm a c / c) * ((b + c) * (b + 2 * c))))),
      E.model = T ∧
      ∃ M : ℤ, M = ((t * (Nat.lcm a c / c) : ℕ) : ℤ) * (b + c - a) ∧ 0 < M :=
  Erdos634.BeesonColoring.Cor7.thm15_converse_M a b c t ha hb ht h hcb (tile_alpha_irr a b c ha hb h)

/-- `alpha not in Q pi` implies the target `(2 alpha, alpha, 2 beta)` is not similar to the tile `(alpha, beta, 2 alpha + beta)`. -/
theorem nonsim_of_irr {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) :
    ¬ Triple3 (2 * α) α (2 * β) α β (2 * α + β) := by
  unfold Triple3
  intro h
  apply hα
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨1 / 7, by push_cast; linarith⟩
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨1 / 3, by push_cast; linarith⟩
  · exact ⟨1 / 3, by push_cast; linarith⟩

/-- **Beeson Thm 15, only if**, hypothesis = Beeson's Lemma 1 hypothesis (target not similar to tile); `alpha not in Q pi` derived. -/
theorem thm15_only_if_ns {N : ℕ} (D : CongruentDissection N) {α β k : ℝ} (a b c : ℤ) (hk : 0 < k)
    (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β (k * a) (k * b) (k * c))
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = α)
    (hP2 : D.target.angleAt 2 = 2 * β)
    (hns : ¬ Triple3 (2 * α) α (2 * β) α β (2 * α + β)) :
    0 < c ∧ (2 * Real.sin (α / 2) : ℝ) = (a : ℝ) / c ∧ b * c = c ^ 2 - a ^ 2 ∧ c ∣ a ^ 2 ∧
      ∃ M : ℤ, 0 < M ∧ (N : ℤ) * (b + c - a) ^ 2 = (b + c) * (b + 2 * c) * M ^ 2 := by
  have hα := Erdos634.BeesonH1.lemma1_unconditional D hrel h (by rw [hP0, hP1, hP2]; exact hns)
  exact thm15_only_if D a b c hk hα hrel h hP0 hP1 hP2

/-- **Beeson Cor 7, only if**, hypothesis = target not similar to the tile. -/
theorem cor7_only_if_ns {N : ℕ} (D : CongruentDissection N) {α β A B C : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β A B C)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = α) (hP2 : D.target.angleAt 2 = 2 * β)
    (hns : ¬ Triple3 (2 * α) α (2 * β) α β (2 * α + β)) :
    ∃ q : ℚ, 2 * Real.sin (α / 2) = (q : ℝ) := by
  have hα := Erdos634.BeesonH1.lemma1_unconditional D hrel h (by rw [hP0, hP1, hP2]; exact hns)
  exact cor7_only_if D hα hrel h hP0 hP1 hP2

/-- witness for `thm15_only_if_ns` and `cor7_only_if_ns`: the 77-tiling (tile (2,3,4)); `hns` holds by `nonsim_of_irr`. -/
theorem ns_witness_77 : ∃ D : CongruentDissection 77, ∃ M : ℤ, 0 < M ∧ M = 5 ∧
    (77 : ℤ) * (3 + 4 - 2) ^ 2 = (3 + 4) * (3 + 2 * 4) * M ^ 2 ∧
    ∃ q : ℚ, 2 * Real.sin (Erdos634.Draft.FluxGridWitness.α44 / 2) = (q : ℝ) := by
  obtain ⟨D, h, e0, e1, e2⟩ := Erdos634.BeesonColoring.W77.exists_D77
  have h' : D.model.ThreeAlphaData Erdos634.Draft.FluxGridWitness.α44 Erdos634.Draft.FluxGridWitness.β44
      (1 * ((2 : ℤ) : ℝ)) (1 * ((3 : ℤ) : ℝ)) (1 * ((4 : ℤ) : ℝ)) := by simpa using h
  have hns := nonsim_of_irr Erdos634.Draft.FluxGridWitness.three_α_two_β Erdos634.Draft.FluxGridWitness.α44_irr
  obtain ⟨-, -, -, -, M, hM, heq⟩ :=
    thm15_only_if_ns D 2 3 4 one_pos Erdos634.Draft.FluxGridWitness.three_α_two_β h' e0 e1 e2 hns
  have hq := cor7_only_if_ns D Erdos634.Draft.FluxGridWitness.three_α_two_β h e0 e1 e2 hns
  refine ⟨D, M, hM, ?_, by simpa using heq, hq⟩
  have h1 : M ^ 2 = 25 := by norm_num at heq; nlinarith
  nlinarith

end Erdos634.Draft.BeesonMap19a

#print axioms Erdos634.Draft.BeesonMap19a.tile_alpha_irr
#print axioms Erdos634.Draft.BeesonMap19a.cor6_M_unc
#print axioms Erdos634.Draft.BeesonMap19a.cor6_M_exists_unc_wit_234
#print axioms Erdos634.Draft.BeesonMap19a.nonsim_of_irr
#print axioms Erdos634.Draft.BeesonMap19a.thm15_only_if_ns
#print axioms Erdos634.Draft.BeesonMap19a.ns_witness_77
