import Erdos634.Draft.Wk104J

/-!
# Wk104K: the general reduction (what is left of DCG 19 Theorem 2 for `n >= 19`), 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 2.

`simTrapDec_of_trapezoids`: let `S` be a finite union, with disjoint interiors, of symmetric trapezoids of base angle `2π/n` of ARBITRARY shapes
(leg `h_i`, short base `r_i h_i`), where each shape `r_i` is the value at `cos (2π/n)` of an element `ρ_i` of `Q(cos 2π/n)` whose "midline over leg"
`ρ_i + cos` is positive at every other real place.  Then `S` is a union of SIMILAR symmetric trapezoids.
So for `n >= 19` it suffices to find such a dissection of `R_n` (shapes need not be similar).  No such dissection is constructed here.
-/

namespace Erdos634.Draft.Wk104

open scoped Classical RealInnerProductSpace
open Polynomial
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56

/-- one trapezoid of shape `x + ρ` is one copy of `T(x)` plus a parallelogram -/
theorem trap_SD {co si x ρ h : ℝ} (hc : 0 < co) (hs : 0 < si) (hcs : co ^ 2 + si ^ 2 = 1) (hx : 0 < x) (hρ : 0 < ρ) (ha : 0 < h)
    (N D P : Plane) (hDu : ‖D‖ = 1) (hPu : ‖P‖ = 1) (hDP : ⟪D, P⟫ = 0) (tr : TR co (co / si) (x + 2 * co) si ρ) :
    SD (co / si) (x + 2 * co) si (frImg N D P (trapCoords (co / si) (h * (x + ρ + 2 * co)) (h * si))) := by
  have DD : ⟪D, D⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hDu]; norm_num
  have PP : ⟪P, P⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hPu]; norm_num
  have PD : ⟪P, D⟫ = 0 := by rw [real_inner_comm]; exact hDP
  set Bd : Plane := (- co) • D + si • P with hBd
  have DBd : ⟪-D, Bd⟫ = co := by
    rw [hBd, inner_neg_left, inner_add_right, inner_smul_right, inner_smul_right, DD, hDP]; ring
  have BdU : ‖Bd‖ = 1 := by
    have h2 : ⟪Bd, Bd⟫ = 1 := by
      rw [hBd]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, DD, PP, hDP, PD, RCLike.conj_to_real]
      linear_combination hcs
    rw [real_inner_self_eq_norm_sq] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h2]; norm_num)
  set Tx : Set Plane := frImg N D P (trapCoords (co / si) (h * (x + 2 * co)) (h * si)) with hTx
  set O' : Plane := N + (h * (x + ρ + 2 * co)) • D with hO'
  set Pg : Set Plane := pg O' (-D) Bd (h * ρ) h with hPg
  have S1 : SimTrap (co / si) (x + 2 * co) (si) Tx := ⟨N, D, P, h, ha, hDu, hPu, hDP, rfl⟩
  have S2 : SD (co / si) (x + 2 * co) (si) Pg := tr O' (-D) Bd h ha (by rw [norm_neg, hDu]) BdU DBd
  have cot : ∀ t : ℝ, (t * si) * (co / si) = t * co := by
    intro t; have := hs.ne'; field_simp
  have m1 : ∀ z, z ∈ Tx ↔ ∃ X t : ℝ, 0 ≤ t ∧ t ≤ h ∧ t * co ≤ X ∧ X ≤ h * (x + 2 * co) - t * co ∧ z = N + X • D + (t * si) • P := by
    intro z
    constructor
    · rintro ⟨⟨X, Y⟩, ⟨h0, h1, h2, h3⟩, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Y = t * si := ⟨Y / si, by have := hs.ne'; field_simp⟩
      simp only at h0 h1 h2 h3
      rw [cot] at h2 h3
      exact ⟨X, t, nonneg_of_mul_nonneg_left h0 hs, le_of_mul_le_mul_right h1 hs, h2, h3, rfl⟩
    · rintro ⟨X, t, t0, t1, h2, h3, rfl⟩
      refine ⟨(X, t * si), ⟨mul_nonneg t0 hs.le, mul_le_mul_of_nonneg_right t1 hs.le, ?_, ?_⟩, rfl⟩
      · simp only; rw [cot]; exact h2
      · simp only; rw [cot]; exact h3
  have m2 : ∀ z, z ∈ Pg ↔ ∃ X t : ℝ, 0 ≤ t ∧ t ≤ h ∧ h * (x + 2 * co) - t * co ≤ X ∧ X ≤ h * (x + ρ + 2 * co) - t * co ∧ z = N + X • D + (t * si) • P := by
    intro z
    constructor
    · rintro ⟨u, t, u0, u1, t0, t1, rfl⟩
      refine ⟨h * (x + ρ + 2 * co) - u - t * co, t, t0, t1, by linarith, by linarith, ?_⟩
      rw [hO', hBd]; module
    · rintro ⟨X, t, t0, t1, h2, h3, rfl⟩
      refine ⟨h * (x + ρ + 2 * co) - X - t * co, t, by linarith, by linarith, t0, t1, ?_⟩
      rw [hO', hBd]; module
  have m0 : ∀ z, z ∈ frImg N D P (trapCoords (co / si) (h * (x + ρ + 2 * co)) (h * si)) ↔ ∃ X t : ℝ, 0 ≤ t ∧ t ≤ h ∧ t * co ≤ X ∧ X ≤ h * (x + ρ + 2 * co) - t * co ∧ z = N + X • D + (t * si) • P := by
    intro z
    constructor
    · rintro ⟨⟨X, Y⟩, ⟨h0, h1, h2, h3⟩, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Y = t * si := ⟨Y / si, by have := hs.ne'; field_simp⟩
      simp only at h0 h1 h2 h3
      rw [cot] at h2 h3
      exact ⟨X, t, nonneg_of_mul_nonneg_left h0 hs, le_of_mul_le_mul_right h1 hs, h2, h3, rfl⟩
    · rintro ⟨X, t, t0, t1, h2, h3, rfl⟩
      refine ⟨(X, t * si), ⟨mul_nonneg t0 hs.le, mul_le_mul_of_nonneg_right t1 hs.le, ?_, ?_⟩, rfl⟩
      · simp only; rw [cot]; exact h2
      · simp only; rw [cot]; exact h3
  have mid : ∀ t, 0 ≤ t → t ≤ h → t * co ≤ h * (x + 2 * co) - t * co ∧
      h * (x + 2 * co) - t * co ≤ h * (x + ρ + 2 * co) - t * co := by
    intro t t0 t1
    have h1 : t * co ≤ h * co := mul_le_mul_of_nonneg_right t1 hc.le
    have h2 : 0 < h * x := mul_pos ha hx
    have h3 : 0 < h * ρ := mul_pos ha hρ
    constructor <;> nlinarith
  have uni : frImg N D P (trapCoords (co / si) (h * (x + ρ + 2 * co)) (h * si)) = Tx ∪ Pg := by
    ext z
    rw [Set.mem_union, m0, m1, m2]
    constructor
    · rintro ⟨X, t, t0, t1, h2, h3, rfl⟩
      rcases le_total X (h * (x + 2 * co) - t * co) with c | c
      · exact Or.inl ⟨X, t, t0, t1, h2, c, rfl⟩
      · exact Or.inr ⟨X, t, t0, t1, c, h3, rfl⟩
    · rintro (⟨X, t, t0, t1, h2, h3, rfl⟩ | ⟨X, t, t0, t1, h2, h3, rfl⟩)
      · exact ⟨X, t, t0, t1, h2, le_trans h3 (mid t t0 t1).2, rfl⟩
      · exact ⟨X, t, t0, t1, le_trans (mid t t0 t1).1 h2, h3, rfl⟩
  rw [uni]
  refine SD_union (SD_single S1) S2 ?_
  set g : Plane := D + (co / si) • P with hg
  have gz : ∀ X t : ℝ, ⟪g, N + X • D + (t * si) • P⟫ = ⟪g, N⟫ + (X + t * co) := by
    intro X t
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    have g1 : ⟪g, D⟫ = 1 := by rw [hg, inner_add_left, inner_smul_left, DD, PD]; simp
    have g2 : ⟪g, P⟫ = co / si := by rw [hg, inner_add_left, inner_smul_left, hDP, PP]; simp
    rw [g1, g2, cot]; ring
  have g0 : g ≠ 0 := by
    intro h0
    have g1 : ⟪g, D⟫ = 1 := by rw [hg, inner_add_left, inner_smul_left, DD, PD]; simp
    rw [h0, inner_zero_left] at g1
    exact zero_ne_one g1
  refine disj_halves g0 (r := ⟪g, N⟫ + h * (x + 2 * co)) ?_ ?_
  · intro z hz
    obtain ⟨X, t, t0, t1, h2, h3, rfl⟩ := (m1 z).mp hz
    rw [gz]; linarith
  · intro z hz
    obtain ⟨X, t, t0, t1, h2, h3, rfl⟩ := (m2 z).mp hz
    rw [gz]; linarith


theorem simTrapDec_of_trapezoids (n : ℕ) (hn : 5 ≤ n) [Fact (Irreducible (mp n))]
    (rt : Fin (dg n) → ℝ) (hrt : ∀ j, aeval (rt j) (mp n) = 0) (hinj : Function.Injective rt) (j0 : Fin (dg n)) (hj0 : rt j0 = co n)
    {I : ℕ} (ρ : Fin I → KK n) (O u v : Fin I → Plane) (h : Fin I → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (huv : ∀ i, ⟪u i, v i⟫ = 0) (hh : ∀ i, 0 < h i)
    (hr : ∀ i, 0 < phi n rt hrt j0 (ρ i))
    (hgal : ∀ i j, j ≠ j0 → 0 < phi n rt hrt j (ρ i + AdjoinRoot.root (mp n)))
    (hdis : ∀ i k, i ≠ k →
      Disjoint (interior (frImg (O i) (u i) (v i) (trapCoords (co n / si n) (h i * (phi n rt hrt j0 (ρ i) + 2 * co n)) (h i * si n))))
        (interior (frImg (O k) (u k) (v k) (trapCoords (co n / si n) (h k * (phi n rt hrt j0 (ρ k) + 2 * co n)) (h k * si n))))) :
    SimTrapDec (⋃ i, frImg (O i) (u i) (v i) (trapCoords (co n / si n) (h i * (phi n rt hrt j0 (ρ i) + 2 * co n)) (h i * si n))) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have hc := co_pos n hn
  have hs := si_pos n hn
  have hcs := co_si n
  obtain ⟨x, sq, hx, hsq, hq⟩ := foster n rt hrt hn0 hinj j0 (by rw [hj0]; exact hc) ρ hgal hr
  set x0 := phi n rt hrt j0 x with hx0
  choose q hq0 hqe using hq
  rw [hj0] at hqe
  have w0 : 0 < 2 * (x0 + co n) := by linarith
  have tw : TR (co n) (co n / si n) (x0 + 2 * co n) (si n) (2 * (x0 + co n)) := by
    have := TR_base (c := co n) (s := si n) hc.le hs hcs hx
    rwa [show 2 * x0 + 2 * co n = 2 * (x0 + co n) by ring] at this
  have rho : ∀ i : Fin I, 0 < phi n rt hrt j0 (ρ i) - x0 ∧
      TR (co n) (co n / si n) (x0 + 2 * co n) (si n) (phi n rt hrt j0 (ρ i) - x0) := by
    intro i
    have e := hqe i
    rw [map_sub, ← hx0] at e
    have hne : (Finset.univ : Finset (Fin (dg n))).Nonempty := ⟨j0, Finset.mem_univ _⟩
    have tr := TR_foster hs hcs w0 tw Finset.univ hne (q i) sq (fun k _ => hq0 i k) (fun k _ => hsq k)
    rw [← e] at tr
    refine ⟨?_, tr⟩
    rw [e]
    refine Finset.sum_pos (fun k _ => ?_) hne
    have h1 : (0:ℝ) < (q i k : ℝ) := by exact_mod_cast hq0 i k
    have h2 : (0:ℝ) < (sq k : ℝ) := by exact_mod_cast hsq k
    exact mul_pos h1 (div_pos (mul_pos h2 w0) (by positivity))
  have hSD : SD (co n / si n) (x0 + 2 * co n) (si n)
      (⋃ i, frImg (O i) (u i) (v i) (trapCoords (co n / si n) (h i * (phi n rt hrt j0 (ρ i) + 2 * co n)) (h i * si n))) := by
    refine SD_iUnion (fun i => ?_) hdis
    have := trap_SD (co := _root_.Erdos634.Draft.Wk104.co n) (si := _root_.Erdos634.Draft.Wk104.si n) (x := x0) (ρ := phi n rt hrt j0 (ρ i) - x0) (h := h i) hc hs hcs hx (rho i).1 (hh i)
      (O i) (u i) (v i) (hu i) (hv i) (huv i) (rho i).2
    rwa [show x0 + (phi n rt hrt j0 (ρ i) - x0) = phi n rt hrt j0 (ρ i) by ring] at this
  obtain ⟨F, h1, h2, h3⟩ := hSD
  refine ⟨co n / si n, x0 + 2 * co n, si n, F, hs, by linarith, ?_, h1, h2, h3⟩
  have : si n * (co n / si n) = co n := by have := hs.ne'; field_simp
  rw [mul_assoc, this]; linarith

/-- witness: the hypotheses of `simTrapDec_of_trapezoids` are satisfiable at every `n >= 5` (one trapezoid with short base = leg) -/
theorem wit_reduction (n : ℕ) (hn : 5 ≤ n) : SimTrapDec (⋃ _i : Fin 1, frImg (0 : Erdos634.Geometry.Plane) (U 0) (U (Real.pi / 2))
    (trapCoords (co n / si n) (1 * (1 + 2 * co n)) (1 * si n))) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have : Fact (Irreducible (mp n)) := ⟨mp_irred n hn0⟩
  obtain ⟨rt, hinj, hrt, hle⟩ := exists_roots n hn0
  obtain ⟨j0, hj0⟩ := gam_mem n hn0 rt hinj hrt
  have hg : gam n = co n := rfl
  rw [hg] at hj0
  have key := simTrapDec_of_trapezoids n hn rt hrt hinj j0 hj0 (I := 1) (fun _ => 1) (fun _ => 0) (fun _ => U 0) (fun _ => U (Real.pi / 2))
    (fun _ => 1) (fun _ => norm_U _) (fun _ => norm_U _) (fun _ => by rw [inner_U, zero_sub, Real.cos_neg, Real.cos_pi_div_two])
    (fun _ => one_pos) (fun _ => by rw [map_one]; exact one_pos)
    (fun _ j _ => by
      rw [map_add, map_one, phi_root]
      have hlt : |rt j| < 1 := root_lt_one n hn0 (by rw [hg, abs_of_pos (co_pos n hn)]; exact co_lt_one n hn) (hrt j) (hle j)
      linarith [(abs_lt.mp hlt).1])
    (fun i k hik => absurd (Subsingleton.elim i k) hik)
  simpa only [map_one] using key

end Erdos634.Draft.Wk104
