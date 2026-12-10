import Mathlib
import Erdos634.Draft.Wk32T710Print
import Erdos634.Draft.Wk32EquiRight

/-!
# Wk32: Beeson 1206.1974 v9, Theorem 7.8 and Corollary 7.9 as printed (with the angle clauses), Theorem 7.10 (v), for isosceles ABC including equilateral

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9, Theorems 7.6, 7.8, 7.10, Corollary 7.9, Lemmas 7.5, 7.7), Beeson-Rosu, Laczkovich (DCG 48 (2012) Thm 3.3), Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

`thm78_printed`: ABC isosceles (`hiso`; equilateral allowed), N-tiled by a tile `(alpha, beta, pi/2)`:
(i) `N` square and `alpha = beta = pi/4`, or (ii) `N` twice a square, or (iii) `N = 6 k^2` and `beta = pi/6` or `alpha = pi/6`, or
(iv) `N` an even sum of squares, so `N/2` is also a sum of two squares.  The Lean `Thm78Conc` (BeesonMap24c) dropped the angle clauses of (i), (iii) and the "N/2 also" of (iv);
here they are stated.  Route: rational `alpha`: `thm76_printed`; irrational `alpha`: Lemma 7.5 via `irr_sumsq` and `row3_RP_even_any_label`; equilateral ABC: `equi_right_angles`.
-/

open scoped Classical

namespace Erdos634.Wk32

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.BeesonMap36 Erdos634.BeesonMap34 Erdos634.Wk31 Erdos634.BeesonMap35

/-- `a` is one of the angles of any tile triple. -/
theorem tile_angle_mem {N : ℕ} {D : CongruentDissection N} {x y z a b c : ℝ} (h : TileAngles D x y z) (h' : TileAngles D a b c) :
    a = x ∨ a = y ∨ a = z := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  obtain ⟨τ, g0, g1, g2⟩ := h'
  obtain ⟨j, hj⟩ := σ.surjective (τ 0)
  have e : D.model.angleAt (σ j) = a := by rw [hj]; exact g0
  fin_cases j
  · left; exact e.symm.trans h0
  · right; left; exact e.symm.trans h1
  · right; right; exact e.symm.trans h2

theorem pair_eq {N : ℕ} {D : CongruentDissection N} {a b α β : ℝ} (h : TileAngles D a b (Real.pi / 2))
    (h' : TileAngles D α β (Real.pi / 2)) : (α = a ∧ β = b) ∨ (α = b ∧ β = a) := by
  have hpi := Real.pi_pos
  have s1 := tile_sum h
  have s2 := tile_sum h'
  obtain ⟨-, hb0, -⟩ := tile_pos h
  obtain ⟨ha0, -, -⟩ := tile_pos h
  obtain ⟨-, hβ0, -⟩ := tile_pos h'
  rcases tile_angle_mem h h' with e | e | e
  · left; exact ⟨e, by linarith⟩
  · right; exact ⟨e, by linarith⟩
  · exfalso; linarith

/-- the symmetric core, for the pair `(a, b)` with `b` the base angle of ABC -/
theorem thm78_ab {N : ℕ} (D : CongruentDissection N) {a b : ℝ} (hab : TileAngles D a b (Real.pi / 2))
    (hg : TgtAngles D b b (2 * a)) :
    (IsSquare N ∧ a = Real.pi / 4 ∧ b = Real.pi / 4) ∨ (∃ k : ℕ, N = 2 * k ^ 2) ∨
      (∃ k : ℕ, N = 6 * k ^ 2 ∧ (b = Real.pi / 6 ∨ a = Real.pi / 6)) ∨
      (Even N ∧ (∃ x y : ℕ, N = x ^ 2 + y ^ 2) ∧ ∃ u v : ℕ, N = 2 * (u ^ 2 + v ^ 2)) := by
  have hpi := Real.pi_pos
  have hs := tile_sum hab
  have hN0 : 0 < N := N_pos D
  by_cases hq : ∃ q : ℚ, a = q * Real.pi
  · rcases thm76_printed D hab hg hq with ⟨-, m, hm⟩ | ⟨hsq, hβ⟩ | ⟨k, hk, h | h⟩
    · exact Or.inr (Or.inl ⟨m, hm⟩)
    · exact Or.inl ⟨hsq, by linarith, hβ⟩
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk, Or.inl h.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk, Or.inr h.2⟩))
  · by_cases h2 : ∃ k : ℕ, N = 2 * k ^ 2
    · exact Or.inr (Or.inl h2)
    · have hirr : IrrPi a := hq
      have hlirr : Irrational (Real.sqrt ((N : ℝ) / 2)) := by
        intro hr
        obtain ⟨r, hr⟩ := hr
        apply h2
        have hsq : ((2 * N : ℕ) : ℚ) = (2 * r) * (2 * r) := by
          have : ((2 * N : ℕ) : ℝ) = ((2 * r : ℚ) : ℝ) * ((2 * r : ℚ) : ℝ) := by
            push_cast; rw [hr]
            have := Real.sq_sqrt (show (0 : ℝ) ≤ (N : ℝ) / 2 by positivity)
            nlinarith
          exact_mod_cast this
        obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp (⟨2 * r, hsq⟩ : IsSquare ((2 * N : ℕ) : ℚ))
        exact two_of_sq hm
      obtain ⟨u, v, huv⟩ := irr_sumsq D hab hg hirr hlirr
      have hev : Even N := by
        obtain ⟨hp0, hp1, -⟩ := tile_pos hab
        obtain ⟨ρ, r0, r1, r2⟩ := hab
        obtain ⟨σ, s0, s1, s2⟩ := hg
        have hb : b = Real.pi / 2 - a := by linarith
        exact Erdos634.Geometry.Row3.RP.row3_RP_even_any_label D hp0 (by linarith) (irrational_of_irrPi hirr)
          (p := ρ 0) (q := ρ 2) (fun h => by have := ρ.injective h; exact absurd this (by decide)) r0 r2
          (γ := Real.pi / 2 - a) (Or.inr rfl) (i := σ 0) (j := σ 1)
          (fun h => by have := σ.injective h; exact absurd this (by decide)) (by rw [s0, hb]) (by rw [s1, hb])
      exact Or.inr (Or.inr (Or.inr ⟨hev, ⟨u, v, huv⟩, sumsq_even_half huv hev⟩))

/-- **Beeson 1206.1974 v9, Theorem 7.8, as printed** (isosceles ABC, equilateral allowed; real `CongruentDissection`). -/
theorem thm78_printed {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) {α β : ℝ}
    (ht : TileAngles D α β (Real.pi / 2)) :
    (IsSquare N ∧ α = Real.pi / 4 ∧ β = Real.pi / 4) ∨ (∃ k : ℕ, N = 2 * k ^ 2) ∨
      (∃ k : ℕ, N = 6 * k ^ 2 ∧ (β = Real.pi / 6 ∨ α = Real.pi / 6)) ∨
      (Even N ∧ (∃ x y : ℕ, N = x ^ 2 + y ^ 2) ∧ ∃ u v : ℕ, N = 2 * (u ^ 2 + v ^ 2)) := by
  have hpi := Real.pi_pos
  by_cases hE : Equilateral D
  · have h3 := equi_right_angles D hE ht
    rcases equilateral_tile_iii D hE h3 with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact Or.inr (Or.inl ⟨n, hn⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨n, hn, ?_⟩))
      have s := tile_sum ht
      obtain ⟨ha0, hb0, -⟩ := tile_pos ht
      rcases tile_angle_mem h3 ht with e | e | e
      · right; exact e
      · left; linarith
      · linarith
  · obtain ⟨a, b, hab, hg⟩ := iso_forms D hiso hE ht
    have hp := pair_eq hab ht
    rcases thm78_ab D hab hg with ⟨h1, h2, h3⟩ | h | ⟨k, hk, h⟩ | h
    · rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨h1, by rw [e1]; exact h2, by rw [e2]; exact h3⟩
      · exact Or.inl ⟨h1, by rw [e1]; exact h3, by rw [e2]; exact h2⟩
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Or.inl ⟨k, hk, ?_⟩))
      rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h with h | h <;> simp [e1, e2, h]
    · exact Or.inr (Or.inr (Or.inr h))

/-- The Lean `Thm78Conc` follows from the printed form. -/
theorem conc_of_printed {N : ℕ} {α β : ℝ}
    (h : (IsSquare N ∧ α = Real.pi / 4 ∧ β = Real.pi / 4) ∨ (∃ k : ℕ, N = 2 * k ^ 2) ∨
      (∃ k : ℕ, N = 6 * k ^ 2 ∧ (β = Real.pi / 6 ∨ α = Real.pi / 6)) ∨
      (Even N ∧ (∃ x y : ℕ, N = x ^ 2 + y ^ 2) ∧ ∃ u v : ℕ, N = 2 * (u ^ 2 + v ^ 2))) :
    Erdos634.BeesonMap24c.Thm78Conc N := by
  rcases h with ⟨⟨k, hk⟩, -, -⟩ | h | ⟨k, hk, -⟩ | ⟨he, ⟨x, y, hxy⟩, -⟩
  · exact Or.inl ⟨k, by rw [hk]; ring⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨he, x, y, hxy⟩))

/-- **Theorem 7.10 (v)** for isosceles ABC (equilateral allowed): some clause (i)-(iv) applies to `N`. -/
theorem t710_v_printed {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) {α β : ℝ}
    (ht : TileAngles D α β (Real.pi / 2)) :
    (∃ k : ℕ, N = 2 * k ^ 2) ∨ (∃ x y : ℕ, N = 2 * (x ^ 2 + y ^ 2)) ∨ (∃ k : ℕ, N = k ^ 2) ∨ (∃ k : ℕ, N = 6 * k ^ 2) := by
  rcases thm78_printed D hiso ht with ⟨⟨k, hk⟩, -, -⟩ | h | ⟨k, hk, -⟩ | ⟨-, -, h⟩
  · exact Or.inr (Or.inr (Or.inl ⟨k, by rw [hk]; ring⟩))
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr ⟨k, hk⟩))
  · exact Or.inr (Or.inl h)

/-- **Printed Corollary 7.9**, both clauses, isosceles ABC (equilateral allowed), `N > 2`. -/
theorem c79_printed_all {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) {α β : ℝ}
    (ht : TileAngles D α β (Real.pi / 2)) (hN : 2 < N) :
    ¬ N.Prime ∧ ∀ p : ℕ, p.Prime → N = 2 * p → p % 4 = 3 → N = 6 := by
  have hc := conc_of_printed (thm78_printed D hiso ht)
  refine ⟨fun hp => ?_, fun p hp hNp h4 => Erdos634.BeesonMap24c.c79_two_prime hc hp hNp h4⟩
  have := Erdos634.BeesonMap24c.c79_prime hc hp
  omega

end Erdos634.Wk32

#print axioms Erdos634.Wk32.thm78_printed
#print axioms Erdos634.Wk32.t710_v_printed
#print axioms Erdos634.Wk32.c79_printed_all
