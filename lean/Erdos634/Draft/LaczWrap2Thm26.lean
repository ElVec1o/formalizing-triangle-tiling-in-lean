import Mathlib
import Erdos634.Draft.LaczWrapThm26
import Erdos634.Draft.LaczFormal9x

/-!
# LaczWrap2: DM 140 (1995), Theorem 2.6, wide range of the angle family (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (Discrete Math. 140 (1995), Theorem 2.6), Beeson-Zhang.  Statement-match read: READ_LACZ_DM-Thm2.6_2026-11-21.md.

The existing family (`Laczkovich9x.thm26`) has `r in (7/4, 44/25)`, i.e. `alpha < pi/12`, because it separates the six angle triples by their
largest entries.  The print allows every rational `r > sqrt 3` with `(r^2-3)/(r^2+3) < sin(pi/18)` (so `alpha = 6 arcsin(..) < pi/3`) and
separates the triples by the irrationality of `alpha/pi` (Conway-Jones; NOT in Mathlib).

What is proved here WITHOUT Conway-Jones:
* `bad_finite`: the set `Bad` of `alpha` for which two of the six triples (`sixX/sixY/sixZ`) are permutations of each other is FINITE
  (each of the finitely many (i, j, permutation) conditions is a pair of linear equations in `alpha` and `pi`, which determines `alpha`
  at most once; `E_unique`).
* `thm26_family_wide`: for EVERY rational `r > 0` in the print's range (`3 < r^2`, `sQ r < sin(pi/18)`), either `alphaOf r` is one of the
  finitely many bad values, or the isosceles triangle with base angle `alphaOf r in (0, pi/3)` exists and every such triangle satisfies
  `SixShapes` (`core26w`, a copy of `core26` with `x < pi/18` and the distinctness taken from `alphaOf r not in Bad`).
* `thm26_wide_beyond`: infinitely many `alpha in (pi/12, pi/3)` with `SixShapes` (the old family stays below `pi/12`).
* `thm26_c_ge_six_wide`: the same with `6 <= (cSet T).encard`.
NOT proved (named blocker): that `Bad` contains NO value `alphaOf r` for rational `r` (that is the irrationality of `alpha/pi`, Conway-Jones);
so "for every admissible r" is "for all but finitely many alpha"; and the print's "(< pi/3 with a repaired fifth triple)" beyond sin(pi/18).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 Erdos634.Laczkovich9w Erdos634.Laczkovich9v Erdos634.Laczkovich9u Erdos634.Laczkovich9x

namespace Erdos634.Draft.LaczWrap2Thm26

/-- the permutation condition between triples `i` and `j` at the base angle `alpha`. -/
def E (α : ℝ) (i j : Fin 6) (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ k, (![sixX α j, sixY α j, sixZ α j] : Fin 3 → ℝ) (σ k) = (![sixX α i, sixY α i, sixZ α i] : Fin 3 → ℝ) k

/-- the base angles for which two of the six triples coincide as multisets. -/
def Bad : Set ℝ := {α | ∃ i j : Fin 6, i ≠ j ∧ ∃ σ : Equiv.Perm (Fin 3), E α i j σ}

set_option maxHeartbeats 8000000 in
theorem E_unique (i j : Fin 6) (hij : i ≠ j) (σ : Equiv.Perm (Fin 3)) (α α' : ℝ)
    (h : E α i j σ) (h' : E α' i j σ) : α = α' := by
  have hpi := Real.pi_pos
  have a0 := h 0
  have a1 := h 1
  have a2 := h 2
  have b0 := h' 0
  have b1 := h' 1
  have b2 := h' 2
  rcases perm6 σ with ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ <;>
    rw [s0] at a0 b0 <;> rw [s1] at a1 b1 <;> rw [s2] at a2 b2 <;>
    fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [sixX, sixY, sixZ] at a0 a1 a2 b0 b1 b2 <;> linarith)

theorem bad_finite : Bad.Finite := by
  have hsub : Bad ⊆ ⋃ p : Fin 6 × Fin 6 × Equiv.Perm (Fin 3), {α | p.1 ≠ p.2.1 ∧ E α p.1 p.2.1 p.2.2} := by
    rintro α ⟨i, j, hij, σ, h⟩
    exact Set.mem_iUnion.mpr ⟨(i, j, σ), hij, h⟩
  refine (Set.finite_iUnion fun p => ?_).subset hsub
  apply Set.Subsingleton.finite
  rintro α ⟨hp, h⟩ α' ⟨-, h'⟩
  exact E_unique _ _ hp _ _ _ h h'

/-- `core26` for the print's range `x < pi/18`; distinctness of the six triples is a hypothesis (`6 x not in Bad`). -/
theorem core26w (x : ℝ) (hx0 : 0 < x) (hx1 : x < Real.pi / 18) (hd : 6 * x ∉ Bad) (s u : ℚ) (hs : Real.sin x = s)
    (hu : Real.sqrt 3 * Real.cos x = u) (T : Tri) (hT : HasAngles T (6 * x) (6 * x) (Real.pi - 2 * (6 * x))) :
    SixShapes T := by
  have hpi := Real.pi_pos
  set α := 6 * x with hα
  have h0 : 0 < α := by rw [hα]; linarith
  have h13 : α < Real.pi / 3 := by rw [hα]; linarith
  have p0 : PrintedConcl T α α (Real.pi - 2 * α) := by
    obtain ⟨T', hc, e0, e1, e2⟩ := hT.canon
    exact ⟨T', e0, e1, e2, 1, Erdos634.Laczkovich9.selfDissection T', by
      show T'.carrier = T.carrier; exact hc, Erdos634.Geometry.Tri.Congruent.refl _⟩
  have p1 : PrintedConcl T α (Real.pi / 2 - α) (Real.pi / 2) := by
    obtain ⟨T', hc, e0, e1, e2⟩ := hT.canon
    have hiso : dist (T'.pts 2) (T'.pts 0) = dist (T'.pts 2) (T'.pts 1) :=
      iso_apex2 T' (by rw [e0, e1]) (by rw [e2]; intro h; linarith)
    obtain ⟨D, hDt, hDm⟩ := Erdos634.Laczkovich9.isosceles_split T' hiso
    obtain ⟨a0, a1, a2⟩ := Erdos634.Laczkovich9.isosceles_split_angles T' hiso
    have ha : T'.angleAt 0 = α := e0
    refine ⟨permT (Erdos634.Laczkovich9.halfTri0 T') (Equiv.swap 1 2), ?_, ?_, ?_, 2, D, ?_, ?_⟩
    · rw [vang_permT, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
      show (Erdos634.Laczkovich9.halfTri0 T').angleAt 0 = α
      rw [a0, ha]
    · rw [vang_permT, show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]
      show (Erdos634.Laczkovich9.halfTri0 T').angleAt 2 = _
      rw [a2, ha]
    · rw [vang_permT, show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]
      exact a1
    · rw [hDt, hc]
    · rw [hDm]; exact Erdos634.Geometry.Tri.congruent_relabel _ _
  have p2 : PrintedConcl T α (2 * α) (Real.pi - 3 * α) :=
    thm23_printed α h0 h13 (rat_cos6 x s hs) T hT
  have p3 : PrintedConcl T α ((Real.pi - 3 * α) / 2) ((Real.pi + α) / 2) :=
    Erdos634.LaczL35.thm24_printed α _ _ h0 h13 (by
      obtain ⟨q, hq⟩ := rat_sin_half x s hs; exact ⟨q, hq⟩) rfl rfl T (Or.inl hT)
  have p4 : PrintedConcl T (Real.pi / 3 - 2 * α / 3) α (2 * Real.pi / 3 - α / 3) := by
    have hα'0 : 0 < (Real.pi - 2 * α) / 3 := by linarith
    have hα'1 : (Real.pi - 2 * α) / 3 < Real.pi / 3 := by linarith
    have e1 : α = (Real.pi - 3 * ((Real.pi - 2 * α) / 3)) / 2 := by ring
    have e2 : Real.pi - 2 * α = 3 * ((Real.pi - 2 * α) / 3) := by ring
    have hT' : HasAngles T ((Real.pi - 3 * ((Real.pi - 2 * α) / 3)) / 2) ((Real.pi - 3 * ((Real.pi - 2 * α) / 3)) / 2)
        (3 * ((Real.pi - 2 * α) / 3)) := by
      obtain ⟨σ, a0, a1, a2⟩ := hT
      exact ⟨σ, a0.trans e1, a1.trans e1, a2.trans e2⟩
    have := Erdos634.LaczL35.thm24_printed ((Real.pi - 2 * α) / 3) _ _ hα'0 hα'1 (by
      obtain ⟨q, hq⟩ := rat_sin_alpha' x s u hs hu; exact ⟨q, hq⟩) rfl rfl T
      (Or.inr (Or.inr (Or.inl hT')))
    have ea : (Real.pi - 2 * α) / 3 = Real.pi / 3 - 2 * α / 3 := by ring
    have eb : (Real.pi - 3 * ((Real.pi - 2 * α) / 3)) / 2 = α := e1.symm
    have ec : (Real.pi + (Real.pi - 2 * α) / 3) / 2 = 2 * Real.pi / 3 - α / 3 := by ring
    rw [eb, ec, ea] at this
    exact this
  have p5 : PrintedConcl T α (Real.pi / 3 - α) (2 * Real.pi / 3) :=
    Erdos634.LaczL35.thm25_printed α _ _ h0 h13 (by
      obtain ⟨q, hq⟩ := rat_sqrt3_sin6 x s u hs hu; exact ⟨q, hq⟩) (rat_cos6 x s hs) rfl rfl T (Or.inl hT)
  refine ⟨sixX α, sixY α, sixZ α, ?_, fun i j hij σ h => hd ⟨i, j, hij, σ, h⟩⟩
  intro i
  fin_cases i
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5

theorem sQ_pos' {r : ℚ} (h3 : 3 < r ^ 2) : 0 < sQ r := by
  unfold sQ
  apply div_pos <;> nlinarith

theorem sQ_lt_one' {r : ℚ} (h3 : 3 < r ^ 2) : sQ r < 1 := by
  unfold sQ
  rw [div_lt_one (by nlinarith)]; linarith

section family
variable {r : ℚ} (h0 : 0 < r) (h3 : 3 < r ^ 2) (hs : ((sQ r : ℚ) : ℝ) < Real.sin (Real.pi / 18))
include h0 h3 hs

theorem x_facts_wide : 0 < Real.arcsin ((sQ r : ℚ) : ℝ) ∧ Real.arcsin ((sQ r : ℚ) : ℝ) < Real.pi / 18 ∧
    Real.sin (Real.arcsin ((sQ r : ℚ) : ℝ)) = (sQ r : ℚ) ∧
    Real.sqrt 3 * Real.cos (Real.arcsin ((sQ r : ℚ) : ℝ)) = (uQ r : ℚ) := by
  have hpi := Real.pi_pos
  have hs0 : (0 : ℝ) < (sQ r : ℚ) := by exact_mod_cast sQ_pos' h3
  have hs1 : ((sQ r : ℚ) : ℝ) < 1 := by exact_mod_cast sQ_lt_one' h3
  have hsin : Real.sin (Real.arcsin ((sQ r : ℚ) : ℝ)) = (sQ r : ℚ) :=
    Real.sin_arcsin (by linarith) (by linarith)
  refine ⟨Real.arcsin_pos.mpr hs0, ?_, hsin, ?_⟩
  · refine (Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩).mpr hs
  · have hr3 : (3 : ℝ) < (r : ℝ) ^ 2 := by exact_mod_cast h3
    have hcos : 0 ≤ Real.cos (Real.arcsin ((sQ r : ℚ) : ℝ)) := Real.cos_arcsin_nonneg _
    have hsq : (Real.sqrt 3 * Real.cos (Real.arcsin ((sQ r : ℚ) : ℝ))) ^ 2 = ((uQ r : ℚ) : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have := Real.sin_sq_add_cos_sq (Real.arcsin ((sQ r : ℚ) : ℝ))
      rw [hsin] at this
      have e : Real.cos (Real.arcsin ((sQ r : ℚ) : ℝ)) ^ 2 = 1 - ((sQ r : ℚ) : ℝ) ^ 2 := by linarith
      rw [e]
      unfold sQ uQ; push_cast
      have : (r : ℝ) ^ 2 + 3 ≠ 0 := by positivity
      field_simp; ring
    have hu0 : (0 : ℝ) ≤ ((uQ r : ℚ) : ℝ) := by
      unfold uQ; push_cast; have : (0 : ℝ) < r := by exact_mod_cast h0
      positivity
    exact (sq_eq_sq₀ (by positivity) hu0).mp hsq

end family

/-- **DM 140, Theorem 2.6, the print's range of `r`:** for every rational `r > 0` with `3 < r^2` and `sQ r < sin(pi/18)`, either `alphaOf r` is one of the
finitely many values in `Bad`, or the isosceles triangles with base angle `alphaOf r` exist and all have six non-similar dissection classes. -/
theorem thm26_family_wide (r : ℚ) (h0 : 0 < r) (h3 : 3 < r ^ 2) (hs : ((sQ r : ℚ) : ℝ) < Real.sin (Real.pi / 18)) :
    alphaOf r ∈ Bad ∨ (0 < alphaOf r ∧ alphaOf r < Real.pi / 3 ∧ (∃ T : Tri, HasAngles T (alphaOf r) (alphaOf r) (Real.pi - 2 * alphaOf r)) ∧
      ∀ T : Tri, HasAngles T (alphaOf r) (alphaOf r) (Real.pi - 2 * alphaOf r) → SixShapes T) := by
  by_cases hb : alphaOf r ∈ Bad
  · exact Or.inl hb
  right
  obtain ⟨hx0, hx1, hsin, hu⟩ := x_facts_wide h0 h3 hs
  have hpi := Real.pi_pos
  have hα0 : 0 < alphaOf r := by unfold alphaOf; linarith
  have hα1 : alphaOf r < Real.pi / 3 := by unfold alphaOf; linarith
  refine ⟨hα0, hα1, ?_, fun T hT => core26w _ hx0 hx1 hb (sQ r) (uQ r) hsin hu T hT⟩
  obtain ⟨q, hq⟩ := rat_cos6 (Real.arcsin ((sQ r : ℚ) : ℝ)) (sQ r) hsin
  obtain ⟨R, k, hk1, hk2, hB, hC, r0, r1, r2⟩ := tile23 (alphaOf r) hα0 hα1 q hq
  obtain ⟨T, q', hq', M, C, -, -, ha0, ha1⟩ :=
    Erdos634.Laczkovich9t.thm23_first R k hk1 hk2 hB hC
  have v0 : vang T 0 = alphaOf r := ha0.trans r0
  have v1 : vang T 1 = alphaOf r := ha1.trans r0
  have v2 : vang T 2 = Real.pi - 2 * alphaOf r := by
    have := vang_sum T; linarith
  exact ⟨T, 1, v0, v1, v2⟩

theorem alphaOf_inj_pos : Set.InjOn alphaOf {r : ℚ | 0 < r ∧ 3 < r ^ 2} := by
  rintro r ⟨hr0, hr3⟩ r' ⟨hr0', hr3'⟩ h
  have e : Real.arcsin ((sQ r : ℚ) : ℝ) = Real.arcsin ((sQ r' : ℚ) : ℝ) := by
    unfold alphaOf at h; linarith
  have b : ∀ q : ℚ, 3 < q ^ 2 → ((sQ q : ℚ) : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := fun q hq => by
    have a1 : (0 : ℝ) < ((sQ q : ℚ) : ℝ) := by exact_mod_cast sQ_pos' hq
    have a2 : ((sQ q : ℚ) : ℝ) < 1 := by exact_mod_cast sQ_lt_one' hq
    exact ⟨by linarith, a2.le⟩
  have hq : ((sQ r : ℚ) : ℝ) = ((sQ r' : ℚ) : ℝ) := Real.injOn_arcsin (b r hr3) (b r' hr3') e
  have hq' : sQ r = sQ r' := by exact_mod_cast hq
  unfold sQ at hq'
  rw [div_eq_div_iff (by positivity) (by positivity)] at hq'
  have : r ^ 2 = r' ^ 2 := by nlinarith
  nlinarith [sq_nonneg (r - r'), sq_nonneg (r + r')]

/-- numeric bounds used for the witness interval. -/
theorem sin_pi18_gt : (1 : ℝ) / 6 < Real.sin (Real.pi / 18) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hx : 0 < Real.pi / 18 := by positivity
  have hx1 : Real.pi / 18 ≤ 1 := by linarith
  have := Real.sin_gt_sub_cube hx hx1
  have c : (Real.pi / 18) ^ 3 ≤ (7 / 40 : ℝ) ^ 3 := pow_le_pow_left₀ hx.le (by linarith) 3
  nlinarith

theorem sQ_mid (r : ℚ) (h1 : 2 < r) (h2 : r < 51 / 25) :
    (1 : ℝ) / 7 < ((sQ r : ℚ) : ℝ) ∧ ((sQ r : ℚ) : ℝ) < 1 / 6 := by
  have hr : (0 : ℚ) < r := by linarith
  have a : (1 : ℚ) / 7 < sQ r := by
    unfold sQ
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have b : sQ r < 1 / 6 := by
    unfold sQ
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  constructor
  · have : (((1 : ℚ) / 7 : ℚ) : ℝ) < ((sQ r : ℚ) : ℝ) := by exact_mod_cast a
    push_cast at this; exact this
  · have : ((sQ r : ℚ) : ℝ) < (((1 : ℚ) / 6 : ℚ) : ℝ) := by exact_mod_cast b
    push_cast at this; exact this

theorem alphaOf_gt (r : ℚ) (h1 : 2 < r) (h2 : r < 51 / 25) : Real.pi / 12 < alphaOf r := by
  obtain ⟨a, -⟩ := sQ_mid r h1 h2
  have hr3 : 3 < r ^ 2 := by nlinarith
  have hs1 : ((sQ r : ℚ) : ℝ) < 1 := by exact_mod_cast sQ_lt_one' hr3
  have hpi := Real.pi_pos
  have hsin : Real.sin (Real.arcsin ((sQ r : ℚ) : ℝ)) = (sQ r : ℚ) :=
    Real.sin_arcsin (by linarith) (by linarith)
  unfold alphaOf
  by_contra hle
  rw [not_lt] at hle
  have hx : Real.arcsin ((sQ r : ℚ) : ℝ) ≤ Real.pi / 72 := by linarith
  have hge : 0 ≤ Real.arcsin ((sQ r : ℚ) : ℝ) := Real.arcsin_nonneg.mpr (by linarith)
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx
  rw [hsin] at hm
  have h3 := Real.sin_le (x := Real.pi / 72) (by positivity)
  have := Real.pi_lt_d2
  linarith

/-- **DM 140, Theorem 2.6 beyond the old family:** infinitely many base angles `alpha in (pi/12, pi/3)` with `SixShapes` for every isosceles triangle
`(alpha, alpha, pi - 2 alpha)` (r in (2, 51/25) rational; the finitely many bad values removed). -/
theorem thm26_wide_beyond :
    {α : ℝ | Real.pi / 12 < α ∧ α < Real.pi / 3 ∧ (∃ T : Tri, HasAngles T α α (Real.pi - 2 * α)) ∧
      ∀ T : Tri, HasAngles T α α (Real.pi - 2 * α) → SixShapes T}.Infinite := by
  have hinj : Set.InjOn alphaOf (Set.Ioo (2 : ℚ) (51 / 25)) := by
    refine alphaOf_inj_pos.mono ?_
    rintro r ⟨h1, h2⟩
    exact ⟨by linarith, by nlinarith⟩
  have hinf : (alphaOf '' Set.Ioo (2 : ℚ) (51 / 25)).Infinite :=
    Set.Infinite.image hinj (Set.Ioo_infinite (by norm_num))
  refine (hinf.diff bad_finite).mono ?_
  rintro α ⟨⟨r, ⟨h1, h2⟩, rfl⟩, hb⟩
  have hr0 : 0 < r := by linarith
  have hr3 : 3 < r ^ 2 := by nlinarith
  obtain ⟨-, b⟩ := sQ_mid r h1 h2
  have hs : ((sQ r : ℚ) : ℝ) < Real.sin (Real.pi / 18) := lt_trans b sin_pi18_gt
  rcases thm26_family_wide r hr0 hr3 hs with h | ⟨-, h13, hex, hall⟩
  · exact absurd h hb
  · exact ⟨alphaOf_gt r h1 h2, h13, hex, hall⟩

/-- the same with `c(T) >= 6` as `encard`. -/
theorem thm26_c_ge_six_wide :
    {α : ℝ | Real.pi / 12 < α ∧ α < Real.pi / 3 ∧ ∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ (6 : ℕ∞) ≤ (Erdos634.Laczkovich9.cSet T).encard}.Infinite := by
  refine thm26_wide_beyond.mono ?_
  rintro α ⟨h1, h2, ⟨T, hT⟩, hall⟩
  exact ⟨h1, h2, T, hT, Erdos634.Draft.LaczWrapThm26.sixShapes_encard T (hall T hT)⟩

end Erdos634.Draft.LaczWrap2Thm26

#print axioms Erdos634.Draft.LaczWrap2Thm26.bad_finite
#print axioms Erdos634.Draft.LaczWrap2Thm26.core26w
#print axioms Erdos634.Draft.LaczWrap2Thm26.thm26_family_wide
#print axioms Erdos634.Draft.LaczWrap2Thm26.thm26_wide_beyond
#print axioms Erdos634.Draft.LaczWrap2Thm26.thm26_c_ge_six_wide
