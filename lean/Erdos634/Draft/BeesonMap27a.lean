import Mathlib
import Erdos634.Draft.RMinus4Full
import Erdos634.Draft.PropReductionN2
import Erdos634.Draft.Rows11_13AnyLabel
import Erdos634.Draft.FluxFRow15AnyLabel
import Erdos634.Draft.B3Prime
import Erdos634.Draft.BeesonH1UncColoring
import Erdos634.Draft.BeesonMap19a
import Erdos634.Draft.BeesonMap22c

/-!
# Beeson map, batch 27a: T-T16 (Beeson Theorem 16) and T-T27 (Beeson Theorem 27), for ALL prime `N`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Theorems 13, 15, 16, 18, 22, 26, 27), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Theorem 16: `3 alpha + 2 beta = pi`, `ABC` with angles `(2 alpha, alpha, 2 beta)` is `N`-tiled by the tile `(alpha, beta, gamma)`
(and, as throughout the section, `ABC` is not similar to the tile).  Then `N` is not prime.
`t16` states exactly this for a real `CongruentDissection N`: the printed standing hypothesis "not similar" is `hns`; irrationality of
`alpha/pi` is DERIVED (Laczkovich Theorem 5.1 through `lemma1_unconditional`), and the tile is only assumed to be `ThreeAlphaData`.
No restriction `N % 4 = 3`, no `N > 3`: the repo's `rMinus4` had these because it was written for the prime case N = 3 mod 4.
Route (the printed one in outline): Row 15 flux setup gives the area equation with `s = a/c` rational (`Row15.rational_any_label`),
`FCStep2.chain_unconditional` turns it into `N = 2` (this is the printed `(13)` argument), and `N = 2` is excluded by a counting
argument (at most `N` tile corners of the angle `alpha` sit at target corners, `sum_vcount_alpha_le`, versus `3` of them forced by
Lemma 11), instead of the printed "two angles at a side point sum to pi" argument.

Printed Theorem 27: for `3 alpha + 2 beta = pi`, `ABC` not similar to the tile and `N` prime, the shape of `ABC` is `(2 alpha, beta, alpha + beta)`
or `(beta, 3 alpha, beta)`.  `t27` is exactly this: Lemma 11 (five shapes), then the shape `(alpha,alpha,alpha+2beta)` by `Row11.prime_excluded_any_label`
(Theorem 26's content), `(alpha+beta,alpha+beta,alpha)` by `b3prime` (Theorem 22's content), `(2 alpha, alpha, 2 beta)` by `t16`.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonMap27a

open Erdos634.Geometry Erdos634.Geometry.Row14AnyLabel Erdos634.BeesonColoring Erdos634.Draft.TheoremPConditional Erdos634.Draft.LemmaCAssemble

/-! ### Part A: the chain `N = 2` (body of `rMinus4`, without `N % 4 = 3`, `N > 3`) -/

set_option maxHeartbeats 800000 in
theorem rMinus4_eq_two {N : ℕ} (D : CongruentDissection N) (hNp : N.Prime) {α β a b c : ℝ} (r : ℚ)
    (hirr : IrrPi α) (hrel : 3 * α + 2 * β = Real.pi) (hmod : D.model.ThreeAlphaData α β a b c)
    (ha : a = (r : ℝ) * c) (htgt : TgtAngles D (2 * α) α (2 * β)) : N = 2 := by
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := htgt
  -- Step 2: relabel target by σ so that target vertex k carries angle σ k
  set D' := D.relabelTarget' σ with hD'def
  have hT : ∀ k, D'.target.pts k = D.target.pts (σ k) := fun k => rfl
  -- Step 3: angle transfers via angleAt_of_pts
  have hP0 : D'.target.angleAt 0 = 2 * α := by
    rw [angleAt_of_pts σ hT 0, hσ0]
  have hP1 : D'.target.angleAt 1 = α := by
    rw [angleAt_of_pts σ hT 1, hσ1]
  have hP2 : D'.target.angleAt 2 = 2 * β := by
    rw [angleAt_of_pts σ hT 2, hσ2]
  -- Step 4: D'.model = D.model (rfl), so ThreeAlphaData transfers
  have hmod' : D'.model.ThreeAlphaData α β a b c := hmod
  -- Step 5: apply Row15.setup
  obtain ⟨s, S, hs0, hs1, hcpos, ha', _hb', _hX, _hZ, hSc, harea⟩ :=
    Row15.setup D' hirr hrel hmod' hP0 hP1 hP2
  -- Step 6: s = (r : ℝ)  (from ha' : a = s*c and ha : a = r*c and 0 < c)
  have hsr : s = (r : ℝ) := by
    have : s * c = (r : ℝ) * c := ha'.symm.trans ha
    exact mul_right_cancel₀ hcpos.ne' this
  -- Step 7: write r in lowest terms
  -- r.num and r.den are coprime natural/int
  -- Get positivity of r
  have hr_pos : 0 < (r : ℝ) := hsr ▸ hs0
  have hr_lt1 : (r : ℝ) < 1 := hsr ▸ hs1
  -- r.num > 0
  have hrnum_pos : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hr_pos)
  -- r.den > 0
  have hrden_pos : (0 : ℤ) < r.den := by exact_mod_cast r.pos
  -- r.num < r.den: from (r:ℝ) < 1 and r = r.num / r.den
  have hrnum_lt_den : r.num < r.den := by
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hrcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      rw [Rat.cast_def]
    rw [hrcast, div_lt_one hd] at hr_lt1
    exact_mod_cast hr_lt1
  -- Coprimality: Rat.isCoprime_num_den gives IsCoprime r.num (r.den : ℤ)
  have hcop : IsCoprime r.num (r.den : ℤ) := Rat.isCoprime_num_den r
  -- Step 8: rewrite harea in terms of r
  -- harea : (N:ℝ) * ((1 - s) * (2 + s))^2 = (S:ℝ)^2 * ((2 - s^2) * (3 - s^2))
  -- substitute s = (r:ℝ)
  rw [hsr] at harea
  -- Step 9: lift to ℤ
  -- Set p = r.num (ℤ), q = r.den cast to ℤ
  set p : ℤ := r.num with hp_def
  set q : ℤ := (r.den : ℤ) with hq_def
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hrden_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hrnum_pos
  have hrpq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    simp [Rat.cast_def, hp_def, hq_def]
  -- Multiply harea by q^4 and rearrange
  -- LHS * q^4: N * ((1 - p/q)*(2 + p/q))^2 * q^4 = N * ((q-p)*(2q+p))^2
  -- RHS * q^4: S^2 * (2 - (p/q)^2) * (3 - (p/q)^2) * q^4 = S^2 * (2q^2 - p^2) * (3q^2 - p^2)
  have harea_int : (N : ℤ) * ((q - p) * (2 * q + p)) ^ 2 =
      S ^ 2 * (2 * q ^ 2 - p ^ 2) * (3 * q ^ 2 - p ^ 2) := by
    have hq4 : (q : ℝ) ^ 4 ≠ 0 := by positivity
    apply_fun (· * (q : ℝ) ^ 4) at harea
    have key : (N : ℝ) * ((q - p) * (2 * q + p)) ^ 2 =
        (S : ℝ) ^ 2 * (2 * q ^ 2 - p ^ 2) * (3 * q ^ 2 - p ^ 2) := by
      rw [hrpq] at harea
      field_simp at harea ⊢
      linarith
    exact_mod_cast key
  -- Step 10: apply chain_unconditional with e=p, f=q, R=(q-p)*(2q+p), M=S
  -- Need hM : S ≠ 0
  have hS_ne : S ≠ 0 := by
    intro hS0
    rw [hS0, Int.cast_zero, zero_mul] at hSc
    -- hSc : 0 = (1 - s) * (2 + s) * D'.target.oppLen 1
    -- (1-s) > 0, (2+s) > 0, oppLen > 0 → contradiction
    have h1s : 0 < 1 - s := by linarith
    have h2s : 0 < 2 + s := by linarith
    have hY : 0 < D'.target.oppLen 1 := D'.target.oppLen_pos 1
    have := mul_pos (mul_pos h1s h2s) hY
    linarith
  -- chain_unconditional needs (N:ℤ) * R^2 = M^2 * (2*f^2 - e^2) * (3*f^2 - e^2)
  -- where R = (q-p)*(2q+p), M = S, e = p, f = q
  exact
    FCStep2.chain_unconditional hcop hNp hrnum_pos hrnum_lt_den hS_ne harea_int

/-! ### Part B: at most `N` tile corners equal to `alpha` sit at the three target corners -/

theorem model_angle_cases3 {T : Erdos634.Geometry.Tri} {α β a b c : ℝ} (hm : T.ThreeAlphaData α β a b c) (j : Fin 3) :
    cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) = α ∨
    cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) = β ∨
    cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) = 2 * α + β := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := hm
  obtain ⟨k, rfl⟩ := σ.surjective j
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

/-- two corners equal to `alpha` in one tile of the `3 alpha + 2 beta = pi` model cannot occur (`alpha` irrational). -/
theorem no_double_alpha {α β θ : ℝ} (hirr : IrrPi α) (hrel : 3 * α + 2 * β = Real.pi)
    (hθ : θ = α) (hδ : ∃ δ, (δ = α ∨ δ = β ∨ δ = 2 * α + β) ∧ θ + θ + δ = Real.pi) : False := by
  obtain ⟨δ, hδ, hsum⟩ := hδ
  have hpi := Real.pi_pos
  subst hθ
  rcases hδ with rfl | rfl | rfl
  · exact hirr ⟨1 / 3, by push_cast; linarith⟩
  · exact hirr ⟨1, by push_cast; linarith⟩
  · exact hirr ⟨1 / 5, by push_cast; linarith⟩

theorem sum_vcount_alpha_le {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ} (hirr : IrrPi α)
    (hrel : 3 * α + 2 * β = Real.pi) (hm : D.model.ThreeAlphaData α β a b c) :
    ∑ k : Fin 3, vcount D k α ≤ N := by
  have hpi := Real.pi_pos
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, cornerAngle (D.model.pts (j + 1)) (D.model.pts j) (D.model.pts (j + 2)) = α := by
    obtain ⟨σ, h0, -⟩ := hm
    exact ⟨σ 0, h0⟩
  have hα0 : 0 < α := hj ▸ Erdos634.MarchFlank.cornerAngle_pos D.model j
  have hαπ : α < Real.pi := hj ▸ Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model j
  set S : Fin 3 → Finset (Fin N) := fun k => {i | (D.tile i).localAngle (D.target.pts k) = α} with hS
  have hdisj : ∀ k ∈ (Finset.univ : Finset (Fin 3)), ∀ l ∈ (Finset.univ : Finset (Fin 3)), k ≠ l →
      Disjoint (S k) (S l) := by
    intro k _ l _ hkl
    rw [Finset.disjoint_left]
    intro i hik hil
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hik hil
    obtain ⟨m, hmk⟩ := vertex_of_localAngle_corner (D.tile i) hik hα0.ne' hαπ.ne (by linarith)
    obtain ⟨m', hml⟩ := vertex_of_localAngle_corner (D.tile i) hil hα0.ne' hαπ.ne (by linarith)
    have hmm : m ≠ m' := by
      rintro rfl
      exact hkl (D.target.indep.injective (hmk.symm.trans hml))
    rw [← hmk, Tri.localAngle_vertex] at hik
    rw [← hml, Tri.localAngle_vertex] at hil
    obtain ⟨n, hmn, hm'n⟩ := Erdos634.Draft.PropReductionN2.third_vertex m m' hmm
    obtain ⟨k', hk'⟩ := congruent_corner_angles (D.tiles_congruent i).symm n
    have hsum := Erdos634.Draft.LemmaCFinal.sum3
      (fun q => cornerAngle ((D.tile i).pts (q + 1)) ((D.tile i).pts q) ((D.tile i).pts (q + 2))) m m' n hmm hmn hm'n
    have hpiT := Erdos634.Geometry.cornerAngle_sum (D.tile i)
    have hsum' : α + α + cornerAngle (D.model.pts (k' + 1)) (D.model.pts k') (D.model.pts (k' + 2)) = Real.pi := by
      have e : (fun q => cornerAngle ((D.tile i).pts (q + 1)) ((D.tile i).pts q) ((D.tile i).pts (q + 2))) 0
          + (fun q => cornerAngle ((D.tile i).pts (q + 1)) ((D.tile i).pts q) ((D.tile i).pts (q + 2))) 1
          + (fun q => cornerAngle ((D.tile i).pts (q + 1)) ((D.tile i).pts q) ((D.tile i).pts (q + 2))) 2
          = Real.pi := hpiT
      rw [← hsum] at e
      simp only at e
      rw [hik, hil, hk'] at e
      exact e
    exact no_double_alpha hirr hrel rfl
      ⟨_, model_angle_cases3 hm k', hsum'⟩
  calc ∑ k : Fin 3, vcount D k α = ∑ k : Fin 3, (S k).card := rfl
    _ = ((Finset.univ : Finset (Fin 3)).biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = N := by simp

/-- **No `2`-tiling** of a target not similar to a `3 alpha + 2 beta = pi` tile (counting version of the printed argument). -/
theorem no_two_tiling (D : CongruentDissection 2) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hm : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) : False := by
  have hirr := Erdos634.BeesonH1.lemma1_unconditional D hrel hm hns
  obtain ⟨-, h3, -⟩ := lemma11_h1unc D hrel hm hns
  have := sum_vcount_alpha_le D hirr hrel hm
  omega

/-! ### Part C: Theorem 16 -/

/-- **Beeson Theorem 16 (`T-T16`)**, all primes `N`: `3 alpha + 2 beta = pi`, target `(2 alpha, alpha, 2 beta)` not similar to the tile
(`hns`, the printed standing hypothesis), `N`-tiled by the tile `(alpha, beta, gamma)`: `N` is not prime. -/
theorem t16 {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hm : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β))
    (htgt : TgtAngles D (2 * α) α (2 * β)) : ¬ N.Prime := by
  intro hN
  have hirr := Erdos634.BeesonH1.lemma1_unconditional D hrel hm hns
  obtain ⟨σ, hσ0, ha, hσ1, hb, hσ2, hc⟩ := id hm
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ := htgt
  obtain ⟨r, hr1, hr2⟩ := Row15.rational_any_label D α β hirr hrel
    (m₀ := σ 0) (m₁ := σ 1) (m₂ := σ 2) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) hσ0 hσ1 (t₀ := τ 0) (t₁ := τ 1) (τ.injective.ne (by decide)) hτ0 hτ1
  have hN2 := rMinus4_eq_two D hN r hirr hrel hm (by rw [← ha, ← hc]; exact hr1) ⟨τ, hτ0, hτ1, hτ2⟩
  subst hN2
  exact no_two_tiling D hrel hm hns


/-- Witness: all hypotheses of `t16` except `N.Prime` hold on the 77-tiling (target `(2 alpha, alpha, 2 beta)`, tile `(2,3,4)`), so primality is
the only hypothesis `t16` uses that this tiling lacks (`77 = 7 * 11`). -/
theorem t16_wit :
    ∃ D : CongruentDissection 77, ∃ α β a b c : ℝ, 3 * α + 2 * β = Real.pi ∧ D.model.ThreeAlphaData α β a b c ∧
      (¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) ∧
      TgtAngles D (2 * α) α (2 * β) ∧ ¬ (77 : ℕ).Prime := by
  obtain ⟨D, h, e0, e1, e2⟩ := Erdos634.BeesonColoring.W77.exists_D77
  have hns := Erdos634.Draft.BeesonMap19a.nonsim_of_irr Erdos634.Draft.FluxGridWitness.three_α_two_β
    Erdos634.Draft.FluxGridWitness.α44_irr
  have h' : D.model.ThreeAlphaData Erdos634.Draft.FluxGridWitness.α44 Erdos634.Draft.FluxGridWitness.β44
      (1 * ((2 : ℤ) : ℝ)) (1 * ((3 : ℤ) : ℝ)) (1 * ((4 : ℤ) : ℝ)) := by simpa using h
  exact ⟨D, _, _, _, _, _, Erdos634.Draft.FluxGridWitness.three_α_two_β, h',
    by rw [e0, e1, e2]; exact hns, ⟨1, by simpa using e0, by simpa using e1, by simpa using e2⟩, by norm_num⟩

/-! ### Part D: Theorem 27 -/

theorem triple3_tgt {N : ℕ} (D : CongruentDissection N) {x y z : ℝ}
    (h : Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) x y z) : TgtAngles D x y z := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨1, by simpa using h1, by simpa using h2, by simpa using h3⟩
  · exact ⟨Equiv.swap 1 2, by simpa using h1, by simpa using h3, by simpa using h2⟩
  · exact ⟨Equiv.swap 0 1, by simpa using h2, by simpa using h1, by simpa using h3⟩
  · exact ⟨(finRotate 3).symm, by
      have : (finRotate 3).symm 0 = 2 := by decide
      rw [this]; exact h3, by
      have : (finRotate 3).symm 1 = 0 := by decide
      rw [this]; exact h1, by
      have : (finRotate 3).symm 2 = 1 := by decide
      rw [this]; exact h2⟩
  · exact ⟨finRotate 3, by
      have : (finRotate 3) 0 = 1 := by decide
      rw [this]; exact h2, by
      have : (finRotate 3) 1 = 2 := by decide
      rw [this]; exact h3, by
      have : (finRotate 3) 2 = 0 := by decide
      rw [this]; exact h1⟩
  · exact ⟨Equiv.swap 0 2, by simpa using h3, by simpa using h2, by simpa using h1⟩

theorem tgt_swap23 {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TgtAngles D x y z) : TgtAngles D x z y := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  refine ⟨σ * Equiv.swap 1 2, ?_, ?_, ?_⟩
  · simpa using h0
  · have : ((σ * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1) = σ 2 := by simp
    rw [this]; exact h2
  · have : ((σ * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2) = σ 1 := by simp
    rw [this]; exact h1

/-- **Beeson Theorem 27 (`T-T27`)**, exactly as printed: `ABC` is `N`-tiled by a tile with angles `(alpha, beta, gamma)`, `3 alpha + 2 beta = pi`, `ABC` not similar to
the tile (`hns`, any vertex correspondence), and `N` PRIME.  Then the shape of `ABC` is `(2 alpha, beta, alpha + beta)` or `(beta, 3 alpha, beta)`
(the two shapes Beeson leaves open).  Any `N`, reflections allowed; no mod-4 restriction. -/
theorem t27 {N : ℕ} (hN : N.Prime) (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hm : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) :
    TgtAngles D β β (3 * α) ∨ TgtAngles D (2 * α) β (α + β) := by
  have hirr := Erdos634.BeesonH1.lemma1_unconditional D hrel hm hns
  obtain ⟨hfive, -⟩ := lemma11_h1unc D hrel hm hns
  unfold FiveShapes at hfive
  rcases hfive with h | h | h | h | h
  · exfalso
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    first
    | exact Row11.prime_excluded_any_label D hirr hrel hm (t₀ := 0) (t₁ := 1) (by decide) ‹_› ‹_› hN
    | exact Row11.prime_excluded_any_label D hirr hrel hm (t₀ := 0) (t₁ := 2) (by decide) ‹_› ‹_› hN
    | exact Row11.prime_excluded_any_label D hirr hrel hm (t₀ := 1) (t₁ := 2) (by decide) ‹_› ‹_› hN
  · left
    exact tgt_swap23 (triple3_tgt D h)
  · exfalso
    have := tgt_swap23 (triple3_tgt D h)
    exact Erdos634.Draft.NSQM.b3prime hN D hirr hrel hm this
  · right
    exact triple3_tgt D h
  · exfalso
    exact t16 D hrel hm hns (triple3_tgt D h) hN

end Erdos634.Draft.BeesonMap27a

#print axioms Erdos634.Draft.BeesonMap27a.t16
#print axioms Erdos634.Draft.BeesonMap27a.t16_wit
#print axioms Erdos634.Draft.BeesonMap27a.t27
