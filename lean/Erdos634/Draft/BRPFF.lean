import Mathlib
import Erdos634.Draft.LaczFormalL5
import Erdos634.Draft.LaczFormalL2a
import Erdos634.Draft.BeesonMap19b
import Erdos634.Draft.BeesonMap25a

/-!
# BRPF F: the PAPER'S OWN case chain for Theorem 42 (exclusion half), with the cited Laczkovich inputs as named hypotheses

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Theorem 42 and its proof; Theorems 3, 4, 5, 7, 9, 19-22, 37, 41, Corollary 8), Laczkovich (DM 140: Thms 4.1, 5.3),
Paliy, Bonfioli (`theoremP_6`), Zhang, Herdt.  Formalization debt, not progress on the /goal outcomes.

Printed proof of Theorem 42 (left to right): `N` prime, `N > 3`, `N = 3 (mod 4)`, `T` is `N`-tiled.  Equilateral: Theorem 3.  Isosceles: Corollary 8 (Theorem 7 = Table 3, lines 1-7).
Not isosceles with commensurable angles: reptiling (Theorem 4).  Otherwise Theorem 9: reptiling, Group 1 or Group 2.  Reptiling: Theorem 5.  Each shape leaf: the shape theorems.

Here:
* `CitedThm3`, `CitedThm4`, `CitedThm7c` (the commensurable half of Theorem 7), `CitedThm9` are the cited results EXACTLY as printed (named `Prop`s; NOT proved; see `internal working notes`).
  UPDATE (2026-10-26, audit pass 2): this line is stale.  Since `BRPFI`, the prime-restricted forms of `CitedThm3/4/7c/9` are PROVED, from `TheoremP6.theoremP_6` (our route), not re-derived from the Laczkovich classification; the unrestricted forms are not in Lean.
  The incommensurable half of Theorem 7 is the Lean theorem `LaczFormal.table3_irr`, used directly.
* `Leaves`: one `Prop` per leaf of the case tree (a shape of `(T, tile)` from Table 3 / Theorem 9 / reptiling), each "no such `N`-tiling with `N` prime, `N > 3`, `N = 3 (mod 4)`".
  The `reptile` leaf is DISCHARGED by `BeesonMap19b.prime_reptile` (`reptile_leaf`).  The others are the shape theorems of the paper (see the table in the doc of `Leaves`);
  `leaves_of_P6` shows the `Leaves` record is TRUE (no vacuity) because `theoremP_6` proves the exclusion for every `D`.
* `prime_tilings_paper_chain`: the case dispatch.  `paper_chain_implies_main`: with `BeesonMap25a.r_t42`'s existence half, the printed iff.
* `chain_isoIrr`: the case "isosceles, non-equilateral, tile with an irrational angle" needs NO cited input (only the leaves).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

namespace Erdos634.Draft.BRPFF

/-- `D` is an isosceles target (two equal angles). -/
def IsoT {N : ℕ} (D : CongruentDissection N) : Prop := ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j

/-- the exclusion we want, for one dissection -/
def Excl (N : ℕ) : Prop := N.Prime → N % 4 = 3 → 3 < N → False

/-- **Theorem 3 (cited), restricted to prime `N = 3 (mod 4)`, `N > 3`.** Printed: equilateral `T`, `N > 3`: `N` is not prime.  Proved in `BRPFI.citedThm3` (from `theoremP_6`). -/
def CitedThm3 : Prop := ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → N % 4 = 3 → 3 < N → Equilateral D → False

/-- **Theorem 4 (cited [10,11]), restricted to prime `N = 3 (mod 4)`, `N > 3`; proved in `BRPFI.citedThm4`.** `T` has commensurable angles and is tiled by `R`; if `T` is not isosceles (or equilateral), or is an isosceles right triangle,
the tiling is a reptiling. -/
def CitedThm4 : Prop := ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → N % 4 = 3 → 3 < N → CommAngles D.target →
  (¬ IsoT D ∨ (IsoT D ∧ ∃ k, D.target.angleAt k = Real.pi / 2)) → SimilarTM D

/-- **Theorem 7, commensurable half (cited), restricted to prime `N = 3 (mod 4)`, `N > 3`; proved in `BRPFI.citedThm7c`.** `T` isosceles, non-equilateral, tile with commensurable angles: one of the first two lines of Table 3 applies
(reptiling, or tile with a right angle `gamma = pi/2` and `T = (beta, beta, 2 alpha)`). -/
def CitedThm7c : Prop := ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → N % 4 = 3 → 3 < N → IsoT D → ¬ Equilateral D → CommAngles D.model →
  SimilarTM D ∨ ∃ α β : ℝ, TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α)

/-- **Theorem 9 (cited, Laczkovich Thm 4.1 corollary), restricted to prime `N = 3 (mod 4)`, `N > 3`** (the only case the chain uses; the printed statement has no restriction and
implies this one).  Non-isosceles `T` tiled by `R` with incommensurable angles: reptiling, Group 1 (`3 alpha + 2 beta = pi`, `T = (alpha, 2 alpha, 2 beta)` or `(2 alpha, beta, alpha + beta)`),
or Group 2 (`3 alpha + 3 beta = pi`, `T` one of four).  It is proved in `BRPFI.citedThm9` (from Lemma C and Lemma P), so it is no longer a hypothesis of the final theorem. -/
def CitedThm9 : Prop := ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → N % 4 = 3 → 3 < N →
  ¬ IsoT D → (∃ k, IrrPi (D.model.angleAt k)) →
  SimilarTM D ∨
  (∃ α β : ℝ, 3 * α + 2 * β = Real.pi ∧ TileAngles D α β (2 * α + β) ∧
    (TgtAngles D α (2 * α) (2 * β) ∨ TgtAngles D (2 * α) β (α + β))) ∨
  (∃ α β : ℝ, 3 * α + 3 * β = Real.pi ∧ TileAngles D α β (2 * Real.pi / 3) ∧
    (TgtAngles D α (2 * α) (3 * β) ∨ TgtAngles D α (2 * β) (2 * α + β) ∨
     TgtAngles D α (α + β) (α + 2 * β) ∨ TgtAngles D (2 * α) (2 * β) (α + β)))

/-- The leaves of the paper's case tree.  Lean theorem that discharges (or would discharge) each:
* `reptile`: `BeesonMap19b.prime_reptile` (with `LaczFormal.reptile_SWW`) -- DISCHARGED here (`reptile_leaf`).
* `iso2` (Table 3 line 2): `BeesonMap35.line2_excluded`; `iso3`: `line3_excluded`; `iso4`: `line4_excluded`; `iso5`: `line5_excluded`; `iso7`: `line7_excluded`; `iso6` (iso-beta): `BRPFC.lemma35_unc`
  + `BeesonMap31c.thm37_j1` (N = j^2 (3k^2-m^2) prime forces j = 1); `BeesonMap34b.line1_excluded` is the reptile line.
* `g1a` (alpha, 2 alpha, 2 beta): `BeesonMap27a.t16`; `g1b` (triquadratic): `BRPFA.r_t41_v3` (+ `r_l39_v3`).
* `g2a..g2d`: `BeesonMap23a.thm19`, `thm20`, `thm21`, `thm22` (via `BeesonMap36` for witnesses).
The shapes are those of `LaczFormal.table3_irr` and of the printed Theorem 9; the wiring from these `TileAngles`/`TgtAngles` forms to the hypothesis forms of the shape theorems
(`ThreeAlphaData`, `TwoPiThreeData`, integer scaling) is NOT done here: those leaves are hypotheses of the chain. -/
structure Leaves : Prop where
  reptile : ∀ (N : ℕ) (D : CongruentDissection N), SimilarTM D → Excl N
  iso2 : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), TileAngles D α β (Real.pi / 2) → TgtAngles D β β (2 * α) → Excl N
  iso3 : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → TileAngles D α β (2 * α) → TgtAngles D α α (Real.pi - 2 * α) → Excl N
  iso4 : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → TileAngles D α β (2 * Real.pi / 3) → TgtAngles D α α (Real.pi - 2 * α) → Excl N
  iso5 : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 2 * β = Real.pi → TileAngles D α β (2 * α + β) →
    TgtAngles D α α (α + 2 * β) → Excl N
  iso6 : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 2 * β = Real.pi → TileAngles D α β (2 * α + β) →
    TgtAngles D β β (3 * α) → Excl N
  iso7 : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 2 * β = Real.pi → TileAngles D α β (2 * α + β) →
    TgtAngles D (α + β) (α + β) α → Excl N
  g1a : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 2 * β = Real.pi → TileAngles D α β (2 * α + β) →
    TgtAngles D α (2 * α) (2 * β) → Excl N
  g1b : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 2 * β = Real.pi → TileAngles D α β (2 * α + β) →
    TgtAngles D (2 * α) β (α + β) → Excl N
  g2a : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 3 * β = Real.pi → TileAngles D α β (2 * Real.pi / 3) →
    TgtAngles D α (2 * α) (3 * β) → Excl N
  g2b : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 3 * β = Real.pi → TileAngles D α β (2 * Real.pi / 3) →
    TgtAngles D α (2 * β) (2 * α + β) → Excl N
  g2c : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 3 * β = Real.pi → TileAngles D α β (2 * Real.pi / 3) →
    TgtAngles D α (α + β) (α + 2 * β) → Excl N
  g2d : ∀ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), IrrPi α → 3 * α + 3 * β = Real.pi → TileAngles D α β (2 * Real.pi / 3) →
    TgtAngles D (2 * α) (2 * β) (α + β) → Excl N

/-- the reptile leaf is discharged by `prime_reptile` -/
theorem reptile_leaf (N : ℕ) (D : CongruentDissection N) (hs : SimilarTM D) : Excl N := by
  intro hp h4 h3
  have := (Erdos634.Draft.BeesonMap19b.prime_reptile hp (by omega) (by omega) D hs).1
  omega

/-- the `Leaves` record is true: `theoremP_6` proves every leaf (so the leaf hypotheses are not vacuous). -/
theorem leaves_of_P6 : Leaves := by
  have e : ∀ (N : ℕ) (D : CongruentDissection N), Excl N := fun N D hp h4 h3 =>
    Erdos634.Draft.TheoremP6.theoremP_6 N D hp h4 h3
  exact ⟨fun N D _ => e N D, fun N D _ _ _ _ => e N D, fun N D _ _ _ _ _ => e N D, fun N D _ _ _ _ _ => e N D,
    fun N D _ _ _ _ _ _ => e N D, fun N D _ _ _ _ _ _ => e N D, fun N D _ _ _ _ _ _ => e N D, fun N D _ _ _ _ _ _ => e N D,
    fun N D _ _ _ _ _ _ => e N D, fun N D _ _ _ _ _ _ => e N D, fun N D _ _ _ _ _ _ => e N D, fun N D _ _ _ _ _ _ => e N D,
    fun N D _ _ _ _ _ _ => e N D⟩

/-- if the tile has an irrational angle and `3 alpha + 2 beta = pi`, `alpha` is irrational -/
theorem irr_alpha32 {N : ℕ} {D : CongruentDissection N} {α β : ℝ} (h3 : 3 * α + 2 * β = Real.pi)
    (ht : TileAngles D α β (2 * α + β)) (hirr : ∃ k, IrrPi (D.model.angleAt k)) : IrrPi α := by
  rintro ⟨q, hq⟩
  obtain ⟨σ, h0, h1, h2⟩ := ht
  obtain ⟨k, hk⟩ := hirr
  obtain ⟨j, rfl⟩ := σ.surjective k
  apply hk
  have hβ : β = (((1 - 3 * q) / 2 : ℚ) : ℝ) * Real.pi := by push_cast; rw [hq] at h3; linarith
  obtain hj | hj | hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · subst hj; exact ⟨q, by rw [h0, hq]⟩
  · subst hj; exact ⟨(1 - 3 * q) / 2, by rw [h1]; exact hβ⟩
  · subst hj; exact ⟨2 * q + (1 - 3 * q) / 2, by rw [h2, hq, hβ]; push_cast; ring⟩

/-- the same for `3 alpha + 3 beta = pi`, tile `(alpha, beta, 2 pi/3)` -/
theorem irr_alpha33 {N : ℕ} {D : CongruentDissection N} {α β : ℝ} (h3 : 3 * α + 3 * β = Real.pi)
    (ht : TileAngles D α β (2 * Real.pi / 3)) (hirr : ∃ k, IrrPi (D.model.angleAt k)) : IrrPi α := by
  rintro ⟨q, hq⟩
  obtain ⟨σ, h0, h1, h2⟩ := ht
  obtain ⟨k, hk⟩ := hirr
  obtain ⟨j, rfl⟩ := σ.surjective k
  apply hk
  have hβ : β = (((1 / 3 - q) : ℚ) : ℝ) * Real.pi := by push_cast; rw [hq] at h3; linarith
  obtain hj | hj | hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · subst hj; exact ⟨q, by rw [h0, hq]⟩
  · subst hj; exact ⟨1 / 3 - q, by rw [h1]; exact hβ⟩
  · subst hj; exact ⟨2 / 3, by rw [h2]; push_cast; ring⟩

/-- Isosceles, non-equilateral, tile with an irrational angle: NO cited input needed (`table3_irr` is Lean); only the leaves. -/
theorem chain_isoIrr (L : Leaves) (N : ℕ) (D : CongruentDissection N) (hI : IsoT D) (hE : ¬ Equilateral D)
    (hirr : ∃ k, IrrPi (D.model.angleAt k)) : Excl N := by
  rcases table3_irr D hI hE hirr with h | ⟨α, β, hα, ht, hg⟩ | ⟨α, β, hα, ht, hg⟩ | ⟨α, β, hα, ht, hg⟩ |
      ⟨α, β, hα, h3, ht, hg⟩ | ⟨α, β, hα, h3, ht, hg⟩ | ⟨α, β, hα, h3, ht, hg⟩
  · exact L.reptile N D h
  · exact L.iso2 N D α β ht hg
  · exact L.iso3 N D α β hα ht hg
  · exact L.iso4 N D α β hα ht hg
  · exact L.iso5 N D α β hα h3 ht hg
  · exact L.iso6 N D α β hα h3 ht hg
  · exact L.iso7 N D α β hα h3 ht hg

/-- **The paper's own case chain for the exclusion half of Theorem 42.** -/
theorem prime_tilings_paper_chain (c3 : CitedThm3) (c4 : CitedThm4) (c7 : CitedThm7c) (c9 : CitedThm9) (L : Leaves)
    (N : ℕ) (D : CongruentDissection N) : Excl N := by
  intro hp h4 h3
  by_cases hE : Equilateral D
  · exact c3 N D hp h4 h3 hE
  by_cases hI : IsoT D
  · by_cases hirr : ∃ k, IrrPi (D.model.angleAt k)
    · exact chain_isoIrr L N D hI hE hirr hp h4 h3
    · have hc : CommAngles D.model := by
        rw [commAngles_iff]
        intro k
        by_contra hk
        exact hirr ⟨k, fun ⟨q, hq⟩ => hk ⟨q, hq⟩⟩
      rcases c7 N D hp h4 h3 hI hE hc with h | ⟨α, β, ht, hg⟩
      · exact L.reptile N D h hp h4 h3
      · exact L.iso2 N D α β ht hg hp h4 h3
  · by_cases hirr : ∃ k, IrrPi (D.model.angleAt k)
    · rcases c9 N D hp h4 h3 hI hirr with h | ⟨α, β, h3', ht, hg⟩ | ⟨α, β, h3', ht, hg⟩
      · exact L.reptile N D h hp h4 h3
      · have hα := irr_alpha32 h3' ht hirr
        rcases hg with hg | hg
        · exact L.g1a N D α β hα h3' ht hg hp h4 h3
        · exact L.g1b N D α β hα h3' ht hg hp h4 h3
      · have hα := irr_alpha33 h3' ht hirr
        rcases hg with hg | hg | hg | hg
        · exact L.g2a N D α β hα h3' ht hg hp h4 h3
        · exact L.g2b N D α β hα h3' ht hg hp h4 h3
        · exact L.g2c N D α β hα h3' ht hg hp h4 h3
        · exact L.g2d N D α β hα h3' ht hg hp h4 h3
    · have hc : CommAngles D.model := by
        rw [commAngles_iff]
        intro k
        by_contra hk
        exact hirr ⟨k, fun ⟨q, hq⟩ => hk ⟨q, hq⟩⟩
      exact L.reptile N D (c4 N D hp h4 h3 (lemma1a D hc) (Or.inl hI)) hp h4 h3

/-- **Bridge**: the paper chain (an exclusion for every `D`) gives the printed Theorem 42, using the existence half of `BeesonMap25a.r_t42`. -/
theorem paper_chain_implies_main
    (chain : ∀ (N : ℕ) (D : CongruentDissection N), Excl N) {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) := by
  constructor
  · rintro ⟨D⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h2, h3, h1⟩ := hcon
    have hodd : N % 2 = 1 := by
      rcases hN.eq_two_or_odd with h | h
      · exact absurd h h2
      · exact h
    exact chain N D hN (by omega) (by have := hN.two_le; omega)
  · exact (Erdos634.Draft.BeesonMap25a.r_t42 hN).2

/-- **The main theorem through the paper's chain**, relative to the four cited inputs and the leaves. -/
theorem prime_tilings_paper_main (c3 : CitedThm3) (c4 : CitedThm4) (c7 : CitedThm7c) (c9 : CitedThm9) (L : Leaves)
    {N : ℕ} (hN : N.Prime) : Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) :=
  paper_chain_implies_main (prime_tilings_paper_chain c3 c4 c7 c9 L) hN

end Erdos634.Draft.BRPFF

#print axioms Erdos634.Draft.BRPFF.prime_tilings_paper_chain
#print axioms Erdos634.Draft.BRPFF.paper_chain_implies_main
#print axioms Erdos634.Draft.BRPFF.leaves_of_P6
#print axioms Erdos634.Draft.BRPFF.chain_isoIrr
