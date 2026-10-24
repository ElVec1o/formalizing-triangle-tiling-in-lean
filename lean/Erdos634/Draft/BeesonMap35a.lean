import Erdos634.Draft.BeesonMap34b
import Erdos634.Draft.LemmaSAll
import Erdos634.Draft.FluxGRow3RPAnyLabel
import Erdos634.Draft.FluxDRow4AnyLabel
import Erdos634.Draft.ThmIsoFull
import Erdos634.Draft.Rows11_13AnyLabel
import Erdos634.Draft.B3Prime

/-!
# Beeson-Rosu (arXiv 2607.23453 v2) Corollary 8 (R-C8), lines 2, 3, 4, 5, 7 of Table 3, and the full corollary

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Cor. 8, Thm 7), Beeson (1206.1974 v7 Thm 3.1, 7.8, 7.9, 11.7; 1206.2229 Thms 22, 26), Laczkovich,
Zhang, Paliy, Bonfioli (v3.2, the printed "[7]" of line 4).  Formalization debt, not progress on the /goal outcomes.

The printed proof disposes of lines 1-5, 7 by citing Beeson Thm 7.8 (line 2), Thm 11.7 (line 3), "[7]" (line 4) and Thms 26, 22 of 1206.2229
(lines 5, 7).  Here every line is excluded by a Lean theorem already in the repository, NOT by the printed geometry of Beeson Thm 7.8/11.7:
* line 2 (tile `(alpha, beta, pi/2)`, target `(beta, beta, 2 alpha)`): `alpha` rational: `LemmaSAll.r0c` (all angles commensurable, Case A);
  `alpha` irrational: `Row3.RP.row3_RP_even_any_label` (N even, so N = 2);
* line 3 (tile `(alpha, beta, 2 alpha)`): `Row4.not_prime_any_label` (printed Beeson-Rosu Row 4, any prime N);
* line 4 (tile `(alpha, beta, 2 pi/3)`, target `(alpha, alpha, pi - 2 alpha)`): `ThmIsoFull.thmIso` (the printed "[7]");
* line 5: `Row11.prime_excluded_any_label` (Beeson Thm 26 content); line 7: `NSQM.b3prime` (Beeson Thm 22 content);
* line 1: `BeesonMap34b.line1_excluded`.
What remains is line 6 `(beta, beta, 3 alpha)`: the printed conclusion `cor8`.
-/

open scoped Classical

namespace Erdos634.BeesonMap35

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.BeesonMap34

private theorem tileAngles_rat {N : ℕ} {D : CongruentDissection N} {α β γ : ℝ} (h : TileAngles D α β γ)
    (q1 q2 q3 : ℚ) (e1 : α = (q1 : ℝ) * Real.pi) (e2 : β = (q2 : ℝ) * Real.pi) (e3 : γ = (q3 : ℝ) * Real.pi) :
    ∀ k, ∃ q : ℚ, D.model.angleAt k = q * Real.pi := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  intro k
  obtain ⟨m, rfl⟩ := σ.surjective k
  rcases fin3_eq m with rfl | rfl | rfl
  · exact ⟨q1, by rw [h0, e1]⟩
  · exact ⟨q2, by rw [h1, e2]⟩
  · exact ⟨q3, by rw [h2, e3]⟩

theorem irrational_of_irrPi {α : ℝ} (h : IrrPi α) : Irrational (α / Real.pi) := by
  rintro ⟨q, hq⟩
  apply h
  refine ⟨q, ?_⟩
  have hp := Real.pi_pos.ne'
  field_simp at hq ⊢
  linarith

/-- **Line 2** (printed: Beeson Thm 7.8): tile `(alpha, beta, pi/2)`, isosceles target `(beta, beta, 2 alpha)`, prime `N > 3`, `N = 3 (mod 4)`:
impossible.  Proof by Case A (`r0c`) if `alpha` is rational, by `row3_RP_even_any_label` otherwise. -/
theorem line2_excluded {N : ℕ} (D : CongruentDissection N) (hN : N.Prime) (h3 : 3 < N) (h4 : N % 4 = 3)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) (hg : TgtAngles D β β (2 * α)) : False := by
  have hsum := tile_sum ht
  by_cases hα : ∃ q : ℚ, α = (q : ℝ) * Real.pi
  · obtain ⟨q, hq⟩ := hα
    exact Erdos634.LemmaSAll.r0c D
      (tileAngles_rat ht q (1 / 2 - q) (1 / 2) hq (by push_cast; linarith) (by push_cast; ring)) hN h4 h3
  · obtain ⟨hp0, -, -⟩ := tile_pos ht
    have hβ0 : 0 < β := (tile_pos ht).2.1
    obtain ⟨σ, h0, h1, h2⟩ := ht
    obtain ⟨τ, g0, g1, -⟩ := hg
    have hev := Row3.RP.row3_RP_even_any_label D hp0 (by linarith) (irrational_of_irrPi hα)
      (p := σ 0) (q := σ 2) (σ.injective.ne (by decide)) h0 h2 (γ := β) (Or.inr (by linarith))
      (i := τ 0) (j := τ 1) (τ.injective.ne (by decide)) g0 g1
    have := (Nat.Prime.even_iff hN).mp hev
    omega

/-- **Line 3** (printed: Beeson Thm 11.7): tile `(alpha, beta, 2 alpha)`, `alpha` irrational, target `(alpha, alpha, pi - 2 alpha)`:
`N` is not prime (any prime `N`). -/
theorem line3_excluded {N : ℕ} (D : CongruentDissection N) (hN : N.Prime)
    {α β : ℝ} (hα : IrrPi α) (ht : TileAngles D α β (2 * α)) (hg : TgtAngles D α α (Real.pi - 2 * α)) : False := by
  have hsum := tile_sum ht
  obtain ⟨σ, h0, h1, h2⟩ := ht
  obtain ⟨τ, g0, g1, -⟩ := hg
  have hd : D.model.TwoAlphaData α (D.model.oppLen (σ 0)) (D.model.oppLen (σ 1)) (D.model.oppLen (σ 2)) :=
    ⟨σ, h0, rfl, by rw [h1]; congr 1; linarith, rfl, h2, rfl⟩
  exact Row4.not_prime_any_label D hα hd (i := τ 0) (j := τ 1) (τ.injective.ne (by decide)) g0 g1 hN

/-- **Line 4** (printed: "[7]", Bonfioli v3.2): tile `(alpha, beta, 2 pi/3)`, `alpha` irrational, target `(alpha, alpha, pi - 2 alpha)`,
prime `N > 3`, `N = 3 (mod 4)`: impossible (`ThmIsoFull.thmIso`). -/
theorem line4_excluded {N : ℕ} (D : CongruentDissection N) (hN : N.Prime) (h3 : 3 < N) (h4 : N % 4 = 3)
    {α β : ℝ} (hα : IrrPi α) (ht : TileAngles D α β (2 * Real.pi / 3)) (hg : TgtAngles D α α (Real.pi - 2 * α)) : False := by
  have hsum := tile_sum ht
  obtain ⟨σ, h0, h1, h2⟩ := ht
  have hd : D.model.TwoPiThreeData α (D.model.oppLen (σ 0)) (D.model.oppLen (σ 1)) (D.model.oppLen (σ 2)) :=
    ⟨σ, h0, rfl, by rw [h1]; congr 1; linarith, rfl, h2, rfl⟩
  exact Erdos634.Draft.ThmIsoFull.thmIso N D hN h4 h3 α _ _ _ hα hd
    (Or.inl (tgt_congr3 hg (by ring)))

private theorem threeAlpha_of_tile {N : ℕ} {D : CongruentDissection N} {α β : ℝ}
    (ht : TileAngles D α β (2 * α + β)) :
    D.model.ThreeAlphaData α β (D.model.oppLen ((Classical.choose ht) 0)) (D.model.oppLen ((Classical.choose ht) 1))
      (D.model.oppLen ((Classical.choose ht) 2)) := by
  obtain ⟨h0, h1, h2⟩ := Classical.choose_spec ht
  exact ⟨Classical.choose ht, h0, rfl, h1, rfl, h2, rfl⟩

/-- **Line 5** (printed: Beeson 1206.2229 Thm 26): target `(alpha, alpha, alpha + 2 beta)`, prime `N`: impossible. -/
theorem line5_excluded {N : ℕ} (D : CongruentDissection N) (hN : N.Prime) {α β : ℝ} (hα : IrrPi α)
    (hrel : 3 * α + 2 * β = Real.pi) (ht : TileAngles D α β (2 * α + β))
    (hg : TgtAngles D α α (α + 2 * β)) : False := by
  obtain ⟨τ, g0, g1, -⟩ := hg
  exact Row11.prime_excluded_any_label D hα hrel (threeAlpha_of_tile ht) (t₀ := τ 0) (t₁ := τ 1)
    (τ.injective.ne (by decide)) g0 g1 hN

/-- **Line 7** (printed: Beeson 1206.2229 Thm 22): target `(alpha + beta, alpha + beta, alpha)`, prime `N`: impossible. -/
theorem line7_excluded {N : ℕ} (D : CongruentDissection N) (hN : N.Prime) {α β : ℝ} (hα : IrrPi α)
    (hrel : 3 * α + 2 * β = Real.pi) (ht : TileAngles D α β (2 * α + β))
    (hg : TgtAngles D (α + β) (α + β) α) : False :=
  Erdos634.Draft.NSQM.b3prime hN D hα hrel (threeAlpha_of_tile ht) hg

/-- **R-C8, full printed statement.**  `T` isosceles, not equilateral, `N`-tiled by `R`, `N` prime, `N > 3`, `N = 3 (mod 4)`: then `alpha` is
not a rational multiple of `pi` and `T, R` are line 6 of Table 3: `3 alpha + 2 beta = pi`, tile `(alpha, beta, 2 alpha + beta)`, `T = (beta, beta, 3 alpha)`.
(The conclusion is stated for the tile angles as the unordered triple `{alpha, beta, 2 alpha + beta}`, as in Table 3.) -/
theorem cor8 {N : ℕ} (D : CongruentDissection N) (hN : N.Prime) (h3 : 3 < N) (h4 : N % 4 = 3)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D) :
    ∃ α β : ℝ, IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ TileAngles D α β (2 * α + β) ∧ TgtAngles D β β (3 * α) := by
  have h1 := line1_excluded D hN h3 h4
  rcases table3 D hiso hne with h | ⟨α, β, ht, hg⟩ | ⟨α, β, hα, ht, hg⟩ | ⟨α, β, hα, ht, hg⟩ |
      ⟨α, β, hα, hrel, ht, hg⟩ | ⟨α, β, hα, hrel, ht, hg⟩ | ⟨α, β, hα, hrel, ht, hg⟩
  · exact absurd h h1
  · exact (line2_excluded D hN h3 h4 ht hg).elim
  · exact (line3_excluded D hN hα ht hg).elim
  · exact (line4_excluded D hN h3 h4 hα ht hg).elim
  · exact (line5_excluded D hN hα hrel ht hg).elim
  · exact ⟨α, β, hα, hrel, ht, hg⟩
  · exact (line7_excluded D hN hα hrel ht hg).elim

end Erdos634.BeesonMap35

#print axioms Erdos634.BeesonMap35.line2_excluded
#print axioms Erdos634.BeesonMap35.line3_excluded
#print axioms Erdos634.BeesonMap35.line4_excluded
#print axioms Erdos634.BeesonMap35.line5_excluded
#print axioms Erdos634.BeesonMap35.line7_excluded
#print axioms Erdos634.BeesonMap35.cor8
