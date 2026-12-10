import Erdos634.Draft.Wk104C
import Erdos634.Draft.Wk104D
import Erdos634.Draft.Wk104E

/-!
# Wk104F: from ANY real closing chain to similar trapezoids; DCG 19 Theorem 2 from the greedy sequence, 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 2 (`R_n` is a finite union of similar symmetric trapezoids).
The chain is the print's (written out there for `n = 7`); the passage from a chain with DIFFERENT shapes to SIMILAR trapezoids (real places of `Q(cos 2π/n)`,
weak approximation, and a decomposition of each link into one copy of `T(x)` and a parallelogram) is ours; for the print's longer chains it replaces
the search for a common shape and any certificate in the number field.

* `thm2_of_admissible`: `n >= 5`, `K`, real shapes `r_i > 0` (`i < K`) with all legs `a_i > 0` (`i <= K`) and the forced last short base positive: `Thm2Stmt n`.
* `thm2_of_greedy`: if the sequence `g` (all shapes zero) satisfies `g_i > 0` (`i <= K`) and `g_{K+1} < 0`, then `Thm2Stmt n`.
-/

namespace Erdos634.Draft.Wk104

open scoped Classical RealInnerProductSpace Pointwise
open Filter Topology Polynomial
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56

/-! ## the chain recursion over any commutative ring -/

/-- the state `(a_i, b_i, e_i)` for the shapes `r` (short base `y_i = r_i a_i`) -/
def st {R : Type*} [CommRing R] (γ : R) (r : ℕ → R) : ℕ → R × R × R
  | 0 => (1, 0, 1)
  | i + 1 => (r i * (st γ r i).1 + 2 * γ * (st γ r i).1 - (st γ r i).2.2, (st γ r i).1, (st γ r i).2.1 + r i * (st γ r i).1)

theorem st_congr {R : Type*} [CommRing R] (γ : R) (r r' : ℕ → R) : ∀ m, (∀ i < m, r i = r' i) → st γ r m = st γ r' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have IH := ih (fun i hi => h i (by omega))
    simp only [st, IH, h m (by omega)]

theorem st_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (γ : R) (r : ℕ → R) (m : ℕ) :
    st (f γ) (fun i => f (r i)) m = (f (st γ r m).1, f (st γ r m).2.1, f (st γ r m).2.2) := by
  induction m with
  | zero => simp [st]
  | succ m ih =>
    simp only [st, ih]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [map_sub, map_add, map_mul, map_ofNat]
    · rfl
    · simp only [map_add, map_mul]

/-- the shapes with the last one forced by the closing condition -/
def forced {F : Type*} [Field F] (γ : F) (r : ℕ → F) (K : ℕ) (i : ℕ) : F :=
  if i = K then (st γ r K).2.2 / (st γ r K).1 - 2 * γ else r i

theorem st_forced {F : Type*} [Field F] (γ : F) (r : ℕ → F) (K m : ℕ) (hm : m ≤ K) : st γ (forced γ r K) m = st γ r m := by
  refine st_congr γ _ _ m (fun i hi => ?_)
  unfold forced
  rw [if_neg (by omega)]

theorem forced_close {F : Type*} [Field F] (γ : F) (r : ℕ → F) (K : ℕ) (h : (st γ r K).1 ≠ 0) :
    (st γ (forced γ r K) (K + 1)).1 = 0 := by
  have e : st γ (forced γ r K) K = st γ r K := st_forced γ r K K (le_refl _)
  simp only [st, e]
  unfold forced
  rw [if_pos rfl]
  field_simp
  ring

theorem forced_map {F G : Type*} [Field F] [Field G] (f : F →+* G) (γ : F) (r : ℕ → F) (K i : ℕ) :
    f (forced γ r K i) = forced (f γ) (fun k => f (r k)) K i := by
  unfold forced
  rw [st_map]
  split_ifs
  · simp only [map_sub, map_div₀, map_mul, map_ofNat]
  · rfl

theorem st_tendsto {α : Type*} {l : Filter α} (c : ℝ) (ρ : α → ℕ → ℝ) (t : ℕ → ℝ) (K : ℕ)
    (h : ∀ i < K, Tendsto (fun m => ρ m i) l (𝓝 (t i))) :
    ∀ i ≤ K, Tendsto (fun m => st c (ρ m) i) l (𝓝 (st c t i)) := by
  intro i
  induction i with
  | zero => intro _; simp only [st]; exact tendsto_const_nhds
  | succ i ih =>
    intro hi
    have IH := ih (by omega)
    have h1 := IH.fst_nhds
    have h2 := IH.snd_nhds.fst_nhds
    have h3 := IH.snd_nhds.snd_nhds
    have hr := h i (by omega)
    simp only [st]
    exact (((hr.mul h1).add (tendsto_const_nhds.mul h1)).sub h3).prodMk_nhds (h1.prodMk_nhds (h2.add (hr.mul h1)))

/-- large equal shapes: `a_i ~ T^i`, `e_i ~ T^i` -/
theorem st_large (c : ℝ) (i : ℕ) :
    Tendsto (fun T : ℝ => (st c (fun _ => T) i).1 / T ^ i) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => (st c (fun _ => T) i).2.1 / T ^ i) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => (st c (fun _ => T) i).2.2 / T ^ i) atTop (𝓝 1) := by
  have inv0 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  induction i with
  | zero => simp only [st, pow_zero, div_one]; exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · have : Tendsto (fun T : ℝ => (st c (fun _ => T) i).1 / T ^ i
          + 2 * c * T⁻¹ * ((st c (fun _ => T) i).1 / T ^ i) - T⁻¹ * ((st c (fun _ => T) i).2.2 / T ^ i)) atTop
          (𝓝 (1 + 2 * c * 0 * 1 - 0 * 1)) :=
        (h1.add ((tendsto_const_nhds.mul inv0).mul h1)).sub (inv0.mul h3)
      have e : (1 : ℝ) + 2 * c * 0 * 1 - 0 * 1 = 1 := by ring
      rw [e] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      simp only [st]
      have := hT.ne'
      rw [pow_succ]
      field_simp
    · have : Tendsto (fun T : ℝ => T⁻¹ * ((st c (fun _ => T) i).1 / T ^ i)) atTop (𝓝 (0 * 1)) := inv0.mul h1
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      simp only [st]
      have := hT.ne'
      rw [pow_succ]
      field_simp
    · have : Tendsto (fun T : ℝ => T⁻¹ * ((st c (fun _ => T) i).2.1 / T ^ i) + (st c (fun _ => T) i).1 / T ^ i) atTop
          (𝓝 (0 * 0 + 1)) := (inv0.mul h2).add h1
      have e : (0 : ℝ) * 0 + 1 = 1 := by ring
      rw [e] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      simp only [st]
      have := hT.ne'
      rw [pow_succ]
      field_simp

theorem large_good (c : ℝ) (hc : |c| < 1) (K : ℕ) :
    ∀ᶠ T : ℝ in atTop, -c < T ∧ (∀ i ≤ K, 0 < (st c (fun _ => T) i).1) ∧
      0 < (st c (fun _ => T) K).2.2 / (st c (fun _ => T) K).1 - c := by
  have apos : ∀ i, ∀ᶠ T : ℝ in atTop, 0 < (st c (fun _ => T) i).1 := by
    intro i
    filter_upwards [(st_large c i).1.eventually (lt_mem_nhds one_pos), eventually_gt_atTop 0] with T h1 h2
    have := mul_pos h1 (pow_pos h2 i)
    rwa [div_mul_cancel₀ _ (pow_pos h2 i).ne'] at this
  have h1 : ∀ᶠ T : ℝ in atTop, ∀ i ∈ Finset.range (K + 1), 0 < (st c (fun _ => T) i).1 :=
    (Finset.eventually_all _).mpr (fun i _ => apos i)
  have h2 : Tendsto (fun T : ℝ => (st c (fun _ => T) K).2.2 / (st c (fun _ => T) K).1) atTop (𝓝 1) := by
    have := (st_large c K).2.2.div (st_large c K).1 one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have : T ^ K ≠ 0 := (pow_pos hT K).ne'
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ this]
  have hc1 : c < 1 := (abs_lt.mp hc).2
  have h3 := h2.eventually (lt_mem_nhds hc1)
  filter_upwards [eventually_gt_atTop (-c), h1, h3] with T a b d
  exact ⟨a, fun i hi => b i (Finset.mem_range.mpr (by omega)), by linarith⟩

/-! ## one link as one copy of `T(x)` plus a parallelogram -/

theorem link_SD (n : ℕ) [NeZero n] (hn : 5 ≤ n) {a b y : ℕ → ℝ} (i : ℕ) (s : Fin n) {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ)
    (ha : 0 < a i) (hy : y i = (x + ρ) * a i) (tr : TR (co n) (co n / si n) (x + 2 * co n) (si n) ρ) :
    SD (co n / si n) (x + 2 * co n) (si n) (piece n a b y i s) := by
  have hc := co_pos n hn
  have hs := si_pos n hn
  have hcs := co_si n
  set h := a i with hh
  set N := Nv n a b i (s + 1) with hN
  set D := Dv n s with hD
  set P := Pv n s with hP
  have hDu : ‖D‖ = 1 := by rw [hD]; exact norm_Dv n s
  have hPu : ‖P‖ = 1 := by rw [hP]; exact norm_Pv n s
  have hDP : ⟪D, P⟫ = 0 := by rw [hD, hP]; exact inner_DP n s
  have DD : ⟪D, D⟫ = 1 := by rw [hD]; exact inner_DD n s
  have PP : ⟪P, P⟫ = 1 := by rw [hP]; exact inner_PP n s
  have PD : ⟪P, D⟫ = 0 := by rw [hD, hP]; exact inner_PD n s
  set Bd : Plane := (- co n) • D + si n • P with hBd
  have DBd : ⟪-D, Bd⟫ = co n := by
    rw [hBd, inner_neg_left, inner_add_right, inner_smul_right, inner_smul_right, DD, hDP]; ring
  have BdU : ‖Bd‖ = 1 := by
    have h2 : ⟪Bd, Bd⟫ = 1 := by
      rw [hBd]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, DD, PP, hDP, PD, RCLike.conj_to_real]
      linear_combination hcs
    rw [real_inner_self_eq_norm_sq] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h2]; norm_num)
  set Tx : Set Plane := frImg N D P (trapCoords (co n / si n) (h * (x + 2 * co n)) (h * si n)) with hTx
  set O' : Plane := N + (h * (x + ρ + 2 * co n)) • D with hO'
  set Pg : Set Plane := pg O' (-D) Bd (h * ρ) h with hPg
  have S1 : SimTrap (co n / si n) (x + 2 * co n) (si n) Tx := ⟨N, D, P, h, ha, hDu, hPu, hDP, rfl⟩
  have S2 : SD (co n / si n) (x + 2 * co n) (si n) Pg := tr O' (-D) Bd h ha (by rw [norm_neg, hDu]) BdU DBd
  have cot : ∀ t : ℝ, (t * si n) * (co n / si n) = t * co n := by
    intro t; have := hs.ne'; field_simp
  have m1 : ∀ z, z ∈ Tx ↔ ∃ X t : ℝ, 0 ≤ t ∧ t ≤ h ∧ t * co n ≤ X ∧ X ≤ h * (x + 2 * co n) - t * co n ∧ z = N + X • D + (t * si n) • P := by
    intro z
    constructor
    · rintro ⟨⟨X, Y⟩, ⟨h0, h1, h2, h3⟩, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Y = t * si n := ⟨Y / si n, by have := hs.ne'; field_simp⟩
      simp only at h0 h1 h2 h3
      rw [cot] at h2 h3
      exact ⟨X, t, nonneg_of_mul_nonneg_left h0 hs, le_of_mul_le_mul_right h1 hs, h2, h3, rfl⟩
    · rintro ⟨X, t, t0, t1, h2, h3, rfl⟩
      refine ⟨(X, t * si n), ⟨mul_nonneg t0 hs.le, mul_le_mul_of_nonneg_right t1 hs.le, ?_, ?_⟩, rfl⟩
      · simp only; rw [cot]; exact h2
      · simp only; rw [cot]; exact h3
  have m2 : ∀ z, z ∈ Pg ↔ ∃ X t : ℝ, 0 ≤ t ∧ t ≤ h ∧ h * (x + 2 * co n) - t * co n ≤ X ∧ X ≤ h * (x + ρ + 2 * co n) - t * co n ∧ z = N + X • D + (t * si n) • P := by
    intro z
    constructor
    · rintro ⟨u, t, u0, u1, t0, t1, rfl⟩
      refine ⟨h * (x + ρ + 2 * co n) - u - t * co n, t, t0, t1, by linarith, by linarith, ?_⟩
      rw [hO', hBd]; module
    · rintro ⟨X, t, t0, t1, h2, h3, rfl⟩
      refine ⟨h * (x + ρ + 2 * co n) - X - t * co n, t, by linarith, by linarith, t0, t1, ?_⟩
      rw [hO', hBd]; module
  have m0 : ∀ z, z ∈ piece n a b y i s ↔ ∃ X t : ℝ, 0 ≤ t ∧ t ≤ h ∧ t * co n ≤ X ∧ X ≤ h * (x + ρ + 2 * co n) - t * co n ∧ z = N + X • D + (t * si n) • P := by
    intro z
    have eB : y i + 2 * co n * h = h * (x + ρ + 2 * co n) := by rw [hy]; ring
    unfold piece
    rw [← hh, eB]
    constructor
    · rintro ⟨⟨X, Y⟩, ⟨h0, h1, h2, h3⟩, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Y = t * si n := ⟨Y / si n, by have := hs.ne'; field_simp⟩
      simp only at h0 h1 h2 h3
      rw [cot] at h2 h3
      exact ⟨X, t, nonneg_of_mul_nonneg_left h0 hs, le_of_mul_le_mul_right h1 hs, h2, h3, rfl⟩
    · rintro ⟨X, t, t0, t1, h2, h3, rfl⟩
      refine ⟨(X, t * si n), ⟨mul_nonneg t0 hs.le, mul_le_mul_of_nonneg_right t1 hs.le, ?_, ?_⟩, rfl⟩
      · simp only; rw [cot]; exact h2
      · simp only; rw [cot]; exact h3
  have mid : ∀ t, 0 ≤ t → t ≤ h → t * co n ≤ h * (x + 2 * co n) - t * co n ∧
      h * (x + 2 * co n) - t * co n ≤ h * (x + ρ + 2 * co n) - t * co n := by
    intro t t0 t1
    have h1 : t * co n ≤ h * co n := mul_le_mul_of_nonneg_right t1 hc.le
    have h2 : 0 < h * x := mul_pos ha hx
    have h3 : 0 < h * ρ := mul_pos ha hρ
    constructor <;> nlinarith
  have uni : piece n a b y i s = Tx ∪ Pg := by
    ext z
    rw [Set.mem_union, m0, m1, m2]
    constructor
    · rintro ⟨X, t, t0, t1, h2, h3, rfl⟩
      rcases le_total X (h * (x + 2 * co n) - t * co n) with c | c
      · exact Or.inl ⟨X, t, t0, t1, h2, c, rfl⟩
      · exact Or.inr ⟨X, t, t0, t1, c, h3, rfl⟩
    · rintro (⟨X, t, t0, t1, h2, h3, rfl⟩ | ⟨X, t, t0, t1, h2, h3, rfl⟩)
      · exact ⟨X, t, t0, t1, h2, le_trans h3 (mid t t0 t1).2, rfl⟩
      · exact ⟨X, t, t0, t1, le_trans (mid t t0 t1).1 h2, h3, rfl⟩
  rw [uni]
  refine SD_union (SD_single S1) S2 ?_
  set g : Plane := D + (co n / si n) • P with hg
  have gz : ∀ X t : ℝ, ⟪g, N + X • D + (t * si n) • P⟫ = ⟪g, N⟫ + (X + t * co n) := by
    intro X t
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    have g1 : ⟪g, D⟫ = 1 := by rw [hg, inner_add_left, inner_smul_left, DD, PD]; simp
    have g2 : ⟪g, P⟫ = co n / si n := by rw [hg, inner_add_left, inner_smul_left, hDP, PP]; simp
    rw [g1, g2, cot]; ring
  have g0 : g ≠ 0 := by
    intro h0
    have g1 : ⟪g, D⟫ = 1 := by rw [hg, inner_add_left, inner_smul_left, DD, PD]; simp
    rw [h0, inner_zero_left] at g1
    exact zero_ne_one g1
  refine disj_halves g0 (r := ⟪g, N⟫ + h * (x + 2 * co n)) ?_ ?_
  · intro z hz
    obtain ⟨X, t, t0, t1, h2, h3, rfl⟩ := (m1 z).mp hz
    rw [gz]; linarith
  · intro z hz
    obtain ⟨X, t, t0, t1, h2, h3, rfl⟩ := (m2 z).mp hz
    rw [gz]; linarith

theorem regPoly_scale (n : ℕ) {s : ℝ} (hs : 0 < s) (r : ℝ) : s • regPoly n r = regPoly n (s * r) := by
  ext z
  simp only [Set.mem_smul_set, regPoly, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩ k
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hw k) hs.le
  · intro hz
    refine ⟨s⁻¹ • z, fun k => ?_, by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
    rw [inner_smul_right]
    have h2 : s⁻¹ * ⟪wvec n k, z⟫ ≤ s⁻¹ * (s * r) := mul_le_mul_of_nonneg_left (hz k) (inv_nonneg.mpr hs.le)
    rwa [← mul_assoc s⁻¹, inv_mul_cancel₀ hs.ne', one_mul] at h2

/-- the chain data built from shapes `r` with the last one forced -/
theorem chain_of_shapes (n : ℕ) [NeZero n] (K : ℕ) (r : ℕ → ℝ) (ha : ∀ i ≤ K, 0 < (st (co n) r i).1)
    (hsh : ∀ i ≤ K, 0 < forced (co n) r K i) :
    Chain n (fun i => (st (co n) (forced (co n) r K) i).1) (fun i => (st (co n) (forced (co n) r K) i).2.1)
      (fun i => (st (co n) (forced (co n) r K) i).2.2)
      (fun i => forced (co n) r K i * (st (co n) (forced (co n) r K) i).1) K where
  a0 := rfl
  b0 := rfl
  e0 := rfl
  ra := fun i _ => by simp only [st]
  rb := fun i _ => by simp only [st]
  re := fun i _ => by simp only [st]
  apos := fun i hi => by
    show 0 < (st (co n) (forced (co n) r K) i).1
    rw [st_forced _ _ _ _ hi]; exact ha i hi
  ypos := fun i hi => by
    refine mul_pos (hsh i hi) ?_
    show 0 < (st (co n) (forced (co n) r K) i).1
    rw [st_forced _ _ _ _ hi]; exact ha i hi
  close := forced_close _ _ _ (ha K (le_refl _)).ne'

/-- **Main theorem.**  Any real closing chain (shapes `r_i > 0`, all legs positive, forced last short base positive) gives a decomposition of the
regular `n`-gon into SIMILAR symmetric trapezoids. -/
theorem thm2_of_admissible (n : ℕ) (hn : 5 ≤ n) (K : ℕ) (r : ℕ → ℝ) (hr : ∀ i < K, 0 < r i)
    (ha : ∀ i ≤ K, 0 < (st (co n) r i).1) (hf : 0 < (st (co n) r K).2.2 - 2 * co n * (st (co n) r K).1) :
    Thm2Stmt n := by
  haveI : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have hc := co_pos n hn
  have hs := si_pos n hn
  have hcs := co_si n
  haveI : Fact (Irreducible (mp n)) := ⟨mp_irred n hn0⟩
  obtain ⟨rt, hinj, hrt, hle⟩ := exists_roots n hn0
  obtain ⟨j0, hj0⟩ := gam_mem n hn0 rt hinj hrt
  have hgam : gam n = co n := rfl
  rw [hgam] at hj0
  have hlt : ∀ j, |rt j| < 1 := by
    intro j
    refine root_lt_one n hn0 ?_ (hrt j) (hle j)
    rw [hgam, abs_of_pos hc]; exact co_lt_one n hn
  -- one large shape `T` good at every place
  have hT : ∀ᶠ T : ℝ in atTop, ∀ j : Fin (dg n), -rt j < T ∧ (∀ i ≤ K, 0 < (st (rt j) (fun _ => T) i).1) ∧
      0 < (st (rt j) (fun _ => T) K).2.2 / (st (rt j) (fun _ => T) K).1 - rt j :=
    eventually_all.mpr (fun j => large_good (rt j) (hlt j) K)
  obtain ⟨T, hT⟩ := hT.exists
  set tg : Fin (dg n) → ℕ → ℝ := fun j i => if j = j0 then r i else T with htg
  -- approximate the targets by elements of the field
  have happ : ∀ (m : ℕ) (i : ℕ), ∃ z : KK n, ∀ j, |phi n rt hrt j z - tg j i| < 1 / ((m : ℝ) + 1) :=
    fun m i => weak_approx n rt hrt hinj (fun j => tg j i) (by positivity)
  choose R hR using happ
  have Rlim : ∀ j i, Tendsto (fun m => phi n rt hrt j (R m i)) atTop (𝓝 (tg j i)) := by
    intro j i
    have h1 : Tendsto (fun m => phi n rt hrt j (R m i) - tg j i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.norm_eq_abs]; exact (hR m i j).le
    have := h1.add_const (tg j i)
    simpa using this
  have slim : ∀ j, ∀ i ≤ K, Tendsto (fun m => st (rt j) (fun k => phi n rt hrt j (R m k)) i) atTop (𝓝 (st (rt j) (tg j) i)) :=
    fun j => st_tendsto (rt j) (fun m k => phi n rt hrt j (R m k)) (tg j) K (fun i _ => Rlim j i)
  -- properties of the targets
  have ta : ∀ j, ∀ i ≤ K, 0 < (st (rt j) (tg j) i).1 := by
    intro j i hi
    by_cases h : j = j0
    · have : tg j = r := by funext k; simp [htg, h]
      rw [this, h, hj0]; exact ha i hi
    · have : tg j = fun _ => T := by funext k; simp [htg, h]
      rw [this]; exact (hT j).2.1 i hi
  have tfree : ∀ j, ∀ i < K, (if j = j0 then (0:ℝ) else -rt j) < tg j i := by
    intro j i hi
    by_cases h : j = j0
    · simp only [htg, h, if_true]; exact hr i hi
    · simp only [htg, if_neg h]; exact (hT j).1
  have tforce : ∀ j, (if j = j0 then 2 * rt j0 else rt j) < (st (rt j) (tg j) K).2.2 / (st (rt j) (tg j) K).1 := by
    intro j
    by_cases h : j = j0
    · have : tg j = r := by funext k; simp [htg, h]
      rw [if_pos h, this, h, hj0, lt_div_iff₀ (ha K (le_refl _))]
      linarith
    · have : tg j = fun _ => T := by funext k; simp [htg, h]
      rw [if_neg h, this]
      linarith [(hT j).2.2]
  have ev : ∀ᶠ m in atTop, ∀ j : Fin (dg n),
      (∀ i ∈ Finset.range (K + 1), 0 < (st (rt j) (fun k => phi n rt hrt j (R m k)) i).1) ∧
      (∀ i ∈ Finset.range K, (if j = j0 then (0:ℝ) else -rt j) < phi n rt hrt j (R m i)) ∧
      (if j = j0 then 2 * rt j0 else rt j)
        < (st (rt j) (fun k => phi n rt hrt j (R m k)) K).2.2 / (st (rt j) (fun k => phi n rt hrt j (R m k)) K).1 := by
    refine eventually_all.mpr (fun j => ?_)
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · refine (Finset.eventually_all _).mpr (fun i hi => ?_)
      have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (slim j i hiK).fst_nhds.eventually (lt_mem_nhds (ta j i hiK))
    · refine (Finset.eventually_all _).mpr (fun i hi => ?_)
      exact (Rlim j i).eventually (lt_mem_nhds (tfree j i (Finset.mem_range.mp hi)))
    · have h1 := (slim j K (le_refl _)).snd_nhds.snd_nhds
      have h2 := (slim j K (le_refl _)).fst_nhds
      exact (h1.div h2 (ta j K (le_refl _)).ne').eventually (lt_mem_nhds (tforce j))
  obtain ⟨m, hm⟩ := ev.exists
  -- the shapes in the field
  set γ : KK n := AdjoinRoot.root (mp n) with hγ
  set rK : Fin (K + 1) → KK n := fun i => forced γ (R m) K i.val with hrK
  have phiF : ∀ j (i : ℕ), phi n rt hrt j (forced γ (R m) K i) = forced (rt j) (fun k => phi n rt hrt j (R m k)) K i := by
    intro j i
    rw [forced_map, hγ, phi_root]
  have hpos : ∀ (i : Fin (K + 1)) j, j ≠ j0 → 0 < phi n rt hrt j (rK i + γ) := by
    intro i j hj
    rw [map_add, hrK]
    simp only
    rw [phiF, hγ, phi_root]
    unfold forced
    split_ifs with h
    · have := (hm j).2.2
      rw [if_neg hj] at this
      linarith
    · have := (hm j).2.1 i.val (Finset.mem_range.mpr (by have := i.isLt; omega))
      rw [if_neg hj] at this
      linarith
  have hpos0 : ∀ i : Fin (K + 1), 0 < phi n rt hrt j0 (rK i) := by
    intro i
    rw [hrK]
    simp only
    rw [phiF]
    unfold forced
    split_ifs with h
    · have := (hm j0).2.2
      rw [if_pos rfl] at this
      linarith
    · have := (hm j0).2.1 i.val (Finset.mem_range.mpr (by have := i.isLt; omega))
      rwa [if_pos rfl] at this
  obtain ⟨x, sq, hx, hsq, hq⟩ := foster n rt hrt hn0 hinj j0 (by rw [hj0]; exact hc) rK hpos hpos0
  set x0 := phi n rt hrt j0 x with hx0
  choose q hq0 hqe using hq
  rw [hj0] at hqe
  -- the real chain
  set rR : ℕ → ℝ := fun k => phi n rt hrt j0 (R m k) with hrR
  have aR : ∀ i ≤ K, 0 < (st (co n) rR i).1 := by
    intro i hi
    have := (hm j0).1 i (Finset.mem_range.mpr (by omega))
    rwa [hj0] at this
  have shR : ∀ i : Fin (K + 1), phi n rt hrt j0 (rK i) = forced (co n) rR K i.val := by
    intro i
    rw [hrK]
    simp only
    rw [phiF, hj0]
  have w0 : 0 < 2 * (x0 + co n) := by linarith
  have tw : TR (co n) (co n / si n) (x0 + 2 * co n) (si n) (2 * (x0 + co n)) := by
    have := TR_base (c := co n) (s := si n) hc.le hs hcs hx
    rwa [show 2 * x0 + 2 * co n = 2 * (x0 + co n) by ring] at this
  have rho : ∀ i : Fin (K + 1), 0 < forced (co n) rR K i.val - x0 ∧
      TR (co n) (co n / si n) (x0 + 2 * co n) (si n) (forced (co n) rR K i.val - x0) := by
    intro i
    have e := hqe i
    rw [map_sub, shR] at e
    have hne : (Finset.univ : Finset (Fin (dg n))).Nonempty := ⟨j0, Finset.mem_univ _⟩
    have tr := TR_foster hs hcs w0 tw Finset.univ hne (q i) sq (fun k _ => hq0 i k) (fun k _ => hsq k)
    rw [← hx0] at e
    rw [← e] at tr
    refine ⟨?_, tr⟩
    rw [e]
    refine Finset.sum_pos (fun k _ => ?_) hne
    have h1 : (0:ℝ) < (q i k : ℝ) := by exact_mod_cast hq0 i k
    have h2 : (0:ℝ) < (sq k : ℝ) := by exact_mod_cast hsq k
    exact mul_pos h1 (div_pos (mul_pos h2 w0) (by positivity))
  have shpos : ∀ i ≤ K, 0 < forced (co n) rR K i := by
    intro i hi
    have := (rho ⟨i, by omega⟩).1
    simp only at this
    linarith
  have H := chain_of_shapes n K rR aR shpos
  set a := fun i => (st (co n) (forced (co n) rR K) i).1 with haa
  set b := fun i => (st (co n) (forced (co n) rR K) i).2.1 with hbb
  set e := fun i => (st (co n) (forced (co n) rR K) i).2.2 with hee
  set y := fun i => forced (co n) rR K i * (st (co n) (forced (co n) rR K) i).1 with hyy
  obtain ⟨hU, hD, -⟩ := chain_tiles n hn H
  have hSD : SD (co n / si n) (x0 + 2 * co n) (si n) (regPoly n (rad n b e K)) := by
    rw [← hU]
    refine SD_iUnion (fun p => ?_) hD
    have hiK : p.1.val ≤ K := Nat.lt_succ_iff.mp p.1.isLt
    have hr1 := rho p.1
    refine link_SD n hn p.1.val p.2 (x := x0) (ρ := forced (co n) rR K p.1.val - x0) hx hr1.1 (H.apos _ hiK) ?_ hr1.2
    show forced (co n) rR K p.1.val * a p.1.val = (x0 + (forced (co n) rR K p.1.val - x0)) * a p.1.val
    ring
  have hrad := rad_pos n hn H
  have dec : SimTrapDec (regPoly n (rad n b e K)) := by
    obtain ⟨F, h1, h2, h3⟩ := hSD
    refine ⟨co n / si n, x0 + 2 * co n, si n, F, hs, by linarith, ?_, h1, h2, h3⟩
    have : si n * (co n / si n) = co n := by have := hs.ne'; field_simp
    rw [mul_assoc, this]; linarith
  intro ρ0 hρ0
  have h := SimTrapDec_smul dec (div_pos hρ0 hrad)
  rw [regPoly_scale n (div_pos hρ0 hrad), div_mul_cancel₀ _ hrad.ne'] at h
  exact h

/-- the greedy sequence: all shapes `0` -/
noncomputable def gq (c : ℝ) (i : ℕ) : ℝ := (st c (fun _ => 0) i).1

/-- **Theorem 2 from the greedy sequence**: it is positive up to `K` and negative at `K+1`. -/
theorem thm2_of_greedy (n : ℕ) (hn : 5 ≤ n) (K : ℕ) (hpos : ∀ i ≤ K, 0 < gq (co n) i) (hneg : gq (co n) (K + 1) < 0) :
    Thm2Stmt n := by
  have lim : ∀ i ≤ K, Tendsto (fun ε : ℝ => st (co n) (fun _ => ε) i) (𝓝 0) (𝓝 (st (co n) (fun _ => 0) i)) := by
    exact st_tendsto (co n) (fun ε _ => ε) (fun _ => 0) K (fun _ _ => tendsto_id)
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i ∈ Finset.range (K + 1), 0 < (st (co n) (fun _ => ε) i).1 := by
    refine (Finset.eventually_all _).mpr (fun i hi => ?_)
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (lim i hiK).fst_nhds.eventually (lt_mem_nhds (hpos i hiK))
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, 0 < (st (co n) (fun _ => ε) K).2.2 - 2 * co n * (st (co n) (fun _ => ε) K).1 := by
    have l := lim K (le_refl _)
    have := l.snd_nhds.snd_nhds.sub (l.fst_nhds.const_mul (2 * co n))
    refine this.eventually (lt_mem_nhds ?_)
    have e : gq (co n) (K + 1) = 2 * co n * (st (co n) (fun _ => 0) K).1 - (st (co n) (fun _ => 0) K).2.2 := by
      simp only [gq, st]; ring
    rw [e] at hneg
    linarith
  have h3 := (h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨ε, ⟨a1, a2⟩, hε⟩ := (h3.and self_mem_nhdsWithin).exists
  exact thm2_of_admissible n hn K (fun _ => ε) (fun _ _ => hε)
    (fun i hi => a1 i (Finset.mem_range.mpr (by omega))) a2

end Erdos634.Draft.Wk104
