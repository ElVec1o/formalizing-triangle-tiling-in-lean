import Erdos634.Draft.Wk56G

/-!
# Wk104E: parallelograms tiled by copies of one symmetric trapezoid, 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (Theorem 2, Proposition 1, Lemma 6); the closure properties
below are the standard ones for tilings by similar rectangles (Freiling-Rinne; Laczkovich-Szekeres), transported to the angle `α`.

`TR c s cm bm hm r`: every parallelogram with angle `α` (`cos α = c`) and side ratio `r` is a finite union, with disjoint interiors, of scaled copies of
the trapezoid `trapCoords cm bm hm`.  `TR` is closed under inversion, sum and positive rational multiples; it contains `2x + 2c` for the model
`T(x)` (leg `1`, short base `x`).  Hence it contains every `Σ q_k (s_k w / (w² + s_k²))` with `w = 2x + 2c` and positive rationals `q_k, s_k` (`TR_foster`).
-/

namespace Erdos634.Draft.Wk104

open scoped RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56

/-- finite decomposition into scaled copies of the model `(c, b, h)`, disjoint interiors -/
def SD (c b h : ℝ) (S : Set Plane) : Prop :=
  ∃ F : Finset (Set Plane), (∀ T ∈ F, SimTrap c b h T) ∧ ⋃₀ (F : Set (Set Plane)) = S ∧
    ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint (interior T) (interior T')

theorem SD_single {c b h : ℝ} {T : Set Plane} (hT : SimTrap c b h T) : SD c b h T := by
  refine ⟨{T}, ?_, by simp, ?_⟩
  · intro U hU
    rw [Finset.mem_singleton] at hU
    rw [hU]; exact hT
  · intro U hU V hV hne
    rw [Finset.mem_singleton] at hU hV
    exact absurd (hU.trans hV.symm) hne

theorem SD_iUnion {c b h : ℝ} {ι : Type*} [Fintype ι] {S : ι → Set Plane} (hS : ∀ i, SD c b h (S i))
    (hd : ∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) : SD c b h (⋃ i, S i) := by
  classical
  choose F hF hU hD using hS
  have sub : ∀ i, ∀ T ∈ F i, T ⊆ S i := by
    intro i T hT z hz
    rw [← hU i]
    exact ⟨T, by exact_mod_cast hT, hz⟩
  refine ⟨Finset.univ.biUnion F, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hT
    exact hF i T hi
  · ext z
    constructor
    · rintro ⟨T, hT, hz⟩
      rw [Finset.mem_coe, Finset.mem_biUnion] at hT
      obtain ⟨i, -, hi⟩ := hT
      exact Set.mem_iUnion.mpr ⟨i, sub i T hi hz⟩
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      rw [← hU i] at hi
      obtain ⟨T, hT, hzT⟩ := hi
      refine ⟨T, ?_, hzT⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, by exact_mod_cast hT⟩
  · intro T hT T' hT' hne
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hT'
    by_cases hij : i = j
    · subst hij
      exact hD i T hi T' hj hne
    · exact (hd i j hij).mono (interior_mono (sub i T hi)) (interior_mono (sub j T' hj))

theorem SD_union {c b h : ℝ} {S T : Set Plane} (hS : SD c b h S) (hT : SD c b h T)
    (hd : Disjoint (interior S) (interior T)) : SD c b h (S ∪ T) := by
  have key : SD c b h (⋃ i : Bool, bif i then S else T) := by
    refine SD_iUnion (fun i => by cases i <;> assumption) (fun i j hij => ?_)
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hd.symm
    · exact hd
    · exact absurd rfl hij
  have e : (⋃ i : Bool, bif i then S else T) = S ∪ T := by
    rw [Set.union_comm]
    ext z
    simp [or_comm]
  rwa [e] at key

/-- two sets on opposite sides of a line have disjoint interiors -/
theorem disj_halves {n : Plane} (hn : n ≠ 0) {r : ℝ} {S T : Set Plane} (hS : ∀ z ∈ S, ⟪n, z⟫ ≤ r) (hT : ∀ z ∈ T, r ≤ ⟪n, z⟫) :
    Disjoint (interior S) (interior T) := by
  rw [Set.disjoint_left]
  intro z hzS hzT
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzS
  have hn0 : 0 < ‖n‖ := norm_pos_iff.mpr hn
  set t : ℝ := ε / (2 * ‖n‖) with ht
  have ht0 : 0 < t := by positivity
  have hmem : z + t • n ∈ interior S := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : z + t • n - z = t • n := by abel
    rw [this, norm_smul, Real.norm_of_nonneg ht0.le, ht]
    have : ε / (2 * ‖n‖) * ‖n‖ = ε / 2 := by field_simp
    rw [this]; linarith
  have h1 := hS _ (interior_subset hmem)
  have h2 := hT z (interior_subset hzT)
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have : 0 < t * ‖n‖ ^ 2 := mul_pos ht0 (by positivity)
  linarith

/-- the parallelogram with corner `O`, sides `p U` and `q V` -/
def pg (O U V : Plane) (p q : ℝ) : Set Plane :=
  {z | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ p ∧ 0 ≤ b ∧ b ≤ q ∧ z = O + a • U + b • V}

theorem pg_swap (O U V : Plane) (p q : ℝ) : pg O U V p q = pg O V U q p := by
  ext z
  constructor <;> rintro ⟨a, b, h1, h2, h3, h4, rfl⟩ <;> exact ⟨b, a, h3, h4, h1, h2, by abel⟩

theorem pg_union (O U V : Plane) {p1 p2 q : ℝ} (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) :
    pg O U V (p1 + p2) q = pg O U V p1 q ∪ pg (O + p1 • U) U V p2 q := by
  ext z
  constructor
  · rintro ⟨a, b, a0, a1, b0, b1, rfl⟩
    rcases le_total a p1 with h | h
    · exact Or.inl ⟨a, b, a0, h, b0, b1, rfl⟩
    · exact Or.inr ⟨a - p1, b, by linarith, by linarith, b0, b1, by module⟩
  · rintro (⟨a, b, a0, a1, b0, b1, rfl⟩ | ⟨a, b, a0, a1, b0, b1, rfl⟩)
    · exact ⟨a, b, a0, by linarith, b0, b1, rfl⟩
    · exact ⟨p1 + a, b, by linarith, by linarith, b0, b1, by module⟩

variable {c s : ℝ}

/-- the unit vector orthogonal to `U` on the side of `V` -/
noncomputable def Wperp (c s : ℝ) (U V : Plane) : Plane := s⁻¹ • (V - c • U)

section frame
variable (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {U V : Plane} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hUV : ⟪U, V⟫ = c)

include hs hU hV hUV hcs in
theorem Wperp_facts : ‖Wperp c s U V‖ = 1 ∧ ⟪U, Wperp c s U V⟫ = 0 ∧ V = c • U + s • Wperp c s U V := by
  have hUU : ⟪U, U⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU]; norm_num
  have hVV : ⟪V, V⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV]; norm_num
  have hVU : ⟪V, U⟫ = c := by rw [real_inner_comm]; exact hUV
  have orth : ⟪U, Wperp c s U V⟫ = 0 := by
    unfold Wperp
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hUU, hUV]; ring
  refine ⟨?_, orth, ?_⟩
  · have h2 : ⟪V - c • U, V - c • U⟫ = s ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hUU, hVV, hVU, hUV, RCLike.conj_to_real]
      linear_combination -hcs
    rw [real_inner_self_eq_norm_sq] at h2
    have h3 : ‖V - c • U‖ = s := by
      have := (sq_eq_sq₀ (norm_nonneg _) hs.le).mp h2
      exact this
    unfold Wperp
    rw [norm_smul, h3, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne']
  · unfold Wperp
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel

end frame

/-- every parallelogram of angle `α` and ratio `r` is decomposable -/
def TR (c cm bm hm r : ℝ) : Prop :=
  ∀ (O U V : Plane) (l : ℝ), 0 < l → ‖U‖ = 1 → ‖V‖ = 1 → ⟪U, V⟫ = c → SD cm bm hm (pg O U V (l * r) l)

variable {cm bm hm : ℝ}

theorem TR_inv {r : ℝ} (hr : 0 < r) (h : TR c cm bm hm r) : TR c cm bm hm r⁻¹ := by
  intro O U V l hl hU hV hUV
  have hVU : ⟪V, U⟫ = c := by rw [real_inner_comm]; exact hUV
  have := h O V U (l * r⁻¹) (mul_pos hl (inv_pos.mpr hr)) hV hU hVU
  have e : l * r⁻¹ * r = l := by field_simp
  rw [e, pg_swap] at this
  exact this

theorem TR_add (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {r1 r2 : ℝ} (h1 : 0 < r1) (h2 : 0 < r2)
    (t1 : TR c cm bm hm r1) (t2 : TR c cm bm hm r2) : TR c cm bm hm (r1 + r2) := by
  intro O U V l hl hU hV hUV
  rw [mul_add, pg_union O U V (mul_pos hl h1).le (mul_pos hl h2).le]
  refine SD_union (t1 O U V l hl hU hV hUV) (t2 _ U V l hl hU hV hUV) ?_
  obtain ⟨hW, hUW, hVeq⟩ := Wperp_facts hs hcs hU hV hUV
  set W := Wperp c s U V with hWd
  have hUU : ⟪U, U⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU]; norm_num
  have hWU : ⟪W, U⟫ = 0 := by rw [real_inner_comm]; exact hUW
  have hWW : ⟪W, W⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hW]; norm_num
  set nv : Plane := U - (c / s) • W with hnv
  have nU : ⟪nv, U⟫ = 1 := by
    rw [hnv, inner_sub_left, inner_smul_left, hUU, hWU]; simp
  have nV : ⟪nv, V⟫ = 0 := by
    rw [hnv, hVeq, inner_sub_left, inner_smul_left, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hUU, hUW, hWU, hWW]
    simp only [RCLike.conj_to_real]
    have := hs.ne'
    field_simp
    ring
  have hn0 : nv ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at nU
    exact zero_ne_one nU
  refine disj_halves hn0 (r := ⟪nv, O⟫ + l * r1) ?_ ?_
  · rintro z ⟨a, b, a0, a1, b0, b1, rfl⟩
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, nU, nV]
    linarith
  · rintro z ⟨a, b, a0, a1, b0, b1, rfl⟩
    rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, nU, nV]
    linarith

theorem TR_natmul (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {r : ℝ} (hr : 0 < r) (h : TR c cm bm hm r) :
    ∀ N : ℕ, TR c cm bm hm (((N + 1 : ℕ) : ℝ) * r) := by
  intro N
  induction N with
  | zero => simpa using h
  | succ N ih =>
    have e : (((N + 1 + 1 : ℕ)) : ℝ) * r = ((N + 1 : ℕ) : ℝ) * r + r := by push_cast; ring
    rw [e]
    exact TR_add hs hcs (mul_pos (by positivity) hr) hr ih h

theorem TR_natmul' (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {r : ℝ} (hr : 0 < r) (h : TR c cm bm hm r) {N : ℕ} (hN : 0 < N) :
    TR c cm bm hm ((N : ℝ) * r) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  exact TR_natmul hs hcs hr h M

theorem TR_qmul (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {r : ℝ} (hr : 0 < r) (h : TR c cm bm hm r) {q : ℚ} (hq : 0 < q) :
    TR c cm bm hm ((q : ℝ) * r) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have ha : 0 < q.num.toNat := by omega
  have hd : 0 < q.den := q.den_pos
  have e : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
    have h1 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum.le
    have h2 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast h1
    rw [h2, Rat.cast_def]
  have t1 := TR_natmul' hs hcs hr h ha
  have p1 : 0 < (q.num.toNat : ℝ) * r := mul_pos (by exact_mod_cast ha) hr
  have t2 := TR_inv p1 t1
  have t3 := TR_natmul' hs hcs (inv_pos.mpr p1) t2 hd
  have p3 : 0 < (q.den : ℝ) * ((q.num.toNat : ℝ) * r)⁻¹ := mul_pos (by exact_mod_cast hd) (inv_pos.mpr p1)
  have t4 := TR_inv p3 t3
  have e2 : ((q.den : ℝ) * ((q.num.toNat : ℝ) * r)⁻¹)⁻¹ = (q : ℝ) * r := by
    rw [e, mul_inv, inv_inv]
    ring
  rwa [e2] at t4

/-- two copies of `T(x)` make a parallelogram of ratio `2x + 2c` -/
theorem TR_base (hc : 0 ≤ c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    TR c (c / s) (x + 2 * c) s (2 * x + 2 * c) := by
  intro O U V l hl hU hV hUV
  obtain ⟨hW, hUW, hVeq⟩ := Wperp_facts hs hcs hU hV hUV
  set W := Wperp c s U V with hWd
  have hUU : ⟪U, U⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU]; norm_num
  have hWU : ⟪W, U⟫ = 0 := by rw [real_inner_comm]; exact hUW
  have hWW : ⟪W, W⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hW]; norm_num
  set R : Set (ℝ × ℝ) := trapCoords (c / s) (l * (x + 2 * c)) (l * s) with hR
  set T1 : Set Plane := frImg O U W R with hT1
  set O2 : Plane := O + (l * (2 * x + 2 * c)) • U + l • V with hO2
  set T2 : Set Plane := frImg O2 (-U) (-W) R with hT2
  have S1 : SimTrap (c / s) (x + 2 * c) s T1 := ⟨O, U, W, l, hl, hU, hW, hUW, rfl⟩
  have S2 : SimTrap (c / s) (x + 2 * c) s T2 :=
    ⟨O2, -U, -W, l, hl, by rw [norm_neg, hU], by rw [norm_neg, hW], by rw [inner_neg_neg, hUW], rfl⟩
  have cot : ∀ t : ℝ, (t * s) * (c / s) = t * c := by
    intro t; have := hs.ne'; field_simp
  -- membership in the two trapezoids, in the coordinates of the parallelogram
  have m1 : ∀ z, z ∈ T1 ↔ ∃ a t : ℝ, 0 ≤ t ∧ t ≤ l ∧ 0 ≤ a ∧ a ≤ l * (x + 2 * c) - 2 * t * c ∧ z = O + a • U + t • V := by
    intro z
    constructor
    · rintro ⟨⟨X, Y⟩, ⟨h0, h1, h2, h3⟩, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Y = t * s := ⟨Y / s, by have := hs.ne'; field_simp⟩
      simp only at h0 h1 h2 h3
      rw [cot] at h2 h3
      refine ⟨X - t * c, t, nonneg_of_mul_nonneg_left h0 hs, le_of_mul_le_mul_right h1 hs, by linarith, by linarith, ?_⟩
      simp only
      rw [hVeq]; module
    · rintro ⟨a, t, t0, t1, a0, a1, rfl⟩
      refine ⟨(a + t * c, t * s), ⟨mul_nonneg t0 hs.le, mul_le_mul_of_nonneg_right t1 hs.le, ?_, ?_⟩, ?_⟩
      · simp only; rw [cot]; linarith
      · simp only; rw [cot]; linarith
      · simp only; rw [hVeq]; module
  have m2 : ∀ z, z ∈ T2 ↔ ∃ a t : ℝ, 0 ≤ t ∧ t ≤ l ∧ l * (x + 2 * c) - 2 * t * c ≤ a ∧ a ≤ l * (2 * x + 2 * c) ∧ z = O + a • U + t • V := by
    intro z
    constructor
    · rintro ⟨⟨X, Y⟩, ⟨h0, h1, h2, h3⟩, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Y = t * s := ⟨Y / s, by have := hs.ne'; field_simp⟩
      simp only at h0 h1 h2 h3
      rw [cot] at h2 h3
      have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left h0 hs
      have t1 : t ≤ l := le_of_mul_le_mul_right h1 hs
      refine ⟨l * (2 * x + 2 * c) - X + t * c, l - t, by linarith, by linarith, by linarith, by linarith, ?_⟩
      simp only [hO2]
      rw [hVeq]; module
    · rintro ⟨a, t, t0, t1, a0, a1, rfl⟩
      refine ⟨(l * (2 * x + 2 * c) - a + (l - t) * c, (l - t) * s),
        ⟨mul_nonneg (by linarith) hs.le, mul_le_mul_of_nonneg_right (by linarith) hs.le, ?_, ?_⟩, ?_⟩
      · simp only; rw [cot]; linarith
      · simp only; rw [cot]; linarith
      · simp only [hO2]; rw [hVeq]; module
  have mid : ∀ t, 0 ≤ t → t ≤ l → 0 ≤ l * (x + 2 * c) - 2 * t * c ∧ l * (x + 2 * c) - 2 * t * c ≤ l * (2 * x + 2 * c) := by
    intro t t0 t1
    have h1 : t * c ≤ l * c := mul_le_mul_of_nonneg_right t1 hc
    have h2 : 0 ≤ t * c := mul_nonneg t0 hc
    have h3 : 0 < l * x := mul_pos hl hx
    constructor <;> nlinarith
  have uni : pg O U V (l * (2 * x + 2 * c)) l = T1 ∪ T2 := by
    ext z
    rw [Set.mem_union, m1, m2]
    constructor
    · rintro ⟨a, t, a0, a1, t0, t1, rfl⟩
      rcases le_total a (l * (x + 2 * c) - 2 * t * c) with h | h
      · exact Or.inl ⟨a, t, t0, t1, a0, h, rfl⟩
      · exact Or.inr ⟨a, t, t0, t1, h, a1, rfl⟩
    · rintro (⟨a, t, t0, t1, a0, a1, rfl⟩ | ⟨a, t, t0, t1, a0, a1, rfl⟩)
      · exact ⟨a, t, a0, le_trans a1 (mid t t0 t1).2, t0, t1, rfl⟩
      · exact ⟨a, t, le_trans (mid t t0 t1).1 a0, a1, t0, t1, rfl⟩
  rw [uni]
  refine SD_union (SD_single S1) (SD_single S2) ?_
  set g : Plane := U + (c / s) • W with hg
  have gU : ⟪g, U⟫ = 1 := by rw [hg, inner_add_left, inner_smul_left, hUU, hWU]; simp
  have gV : ⟪g, V⟫ = 2 * c := by
    rw [hg, hVeq, inner_add_left, inner_smul_left, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hUU, hUW, hWU, hWW]
    simp only [RCLike.conj_to_real]
    have := hs.ne'
    field_simp
    ring
  have g0 : g ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at gU
    exact zero_ne_one gU
  refine disj_halves g0 (r := ⟪g, O⟫ + l * (x + 2 * c)) ?_ ?_
  · intro z hz
    obtain ⟨a, t, t0, t1, a0, a1, rfl⟩ := (m1 z).mp hz
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, gU, gV]
    linarith
  · intro z hz
    obtain ⟨a, t, t0, t1, a0, a1, rfl⟩ := (m2 z).mp hz
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, gU, gV]
    linarith

/-- the Foster combinations of `w` -/
theorem TR_foster (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {w : ℝ} (hw : 0 < w) (tw : TR c cm bm hm w)
    {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (q sk : ι → ℚ) (hq : ∀ k ∈ I, 0 < q k) (hsk : ∀ k ∈ I, 0 < sk k) :
    TR c cm bm hm (∑ k ∈ I, (q k : ℝ) * ((sk k : ℝ) * w / (w ^ 2 + (sk k : ℝ) ^ 2))) := by
  have one : ∀ k ∈ I, 0 < (q k : ℝ) * ((sk k : ℝ) * w / (w ^ 2 + (sk k : ℝ) ^ 2)) ∧
      TR c cm bm hm ((q k : ℝ) * ((sk k : ℝ) * w / (w ^ 2 + (sk k : ℝ) ^ 2))) := by
    intro k hk
    have hS : (0:ℝ) < (sk k : ℝ) := by exact_mod_cast hsk k hk
    have hQ : (0:ℝ) < (q k : ℝ) := by exact_mod_cast hq k hk
    set S : ℝ := (sk k : ℝ) with hSd
    have hg : 0 < S * w / (w ^ 2 + S ^ 2) := div_pos (mul_pos hS hw) (by positivity)
    refine ⟨mul_pos hQ hg, ?_⟩
    have a1 : TR c cm bm hm w⁻¹ := TR_inv hw tw
    have hS2 : 0 < (sk k) ^ 2 := pow_pos (hsk k hk) 2
    have a2 : TR c cm bm hm ((((sk k) ^ 2 : ℚ) : ℝ) * w⁻¹) := TR_qmul hs hcs (inv_pos.mpr hw) a1 hS2
    have e2 : (((sk k) ^ 2 : ℚ) : ℝ) = S ^ 2 := by rw [hSd]; push_cast; ring
    rw [e2] at a2
    have p2 : 0 < S ^ 2 * w⁻¹ := mul_pos (by positivity) (inv_pos.mpr hw)
    have a3 := TR_add hs hcs hw p2 tw a2
    have p3 : 0 < w + S ^ 2 * w⁻¹ := by linarith
    have a4 := TR_inv p3 a3
    have a5 : TR c cm bm hm (S * (w + S ^ 2 * w⁻¹)⁻¹) := TR_qmul hs hcs (inv_pos.mpr p3) a4 (hsk k hk)
    have e5 : S * (w + S ^ 2 * w⁻¹)⁻¹ = S * w / (w ^ 2 + S ^ 2) := by
      have h1 : w + S ^ 2 * w⁻¹ = (w ^ 2 + S ^ 2) / w := by
        have := hw.ne'
        field_simp
      rw [h1, inv_div]; ring
    rw [e5] at a5
    exact TR_qmul hs hcs hg a5 (hq k hk)
  have : ∀ J : Finset ι, J ⊆ I → J.Nonempty →
      0 < ∑ k ∈ J, (q k : ℝ) * ((sk k : ℝ) * w / (w ^ 2 + (sk k : ℝ) ^ 2)) ∧
      TR c cm bm hm (∑ k ∈ J, (q k : ℝ) * ((sk k : ℝ) * w / (w ^ 2 + (sk k : ℝ) ^ 2))) := by
    intro J hJ hne
    induction hne using Finset.Nonempty.cons_induction with
    | singleton k =>
      rw [Finset.sum_singleton]
      exact one k (hJ (Finset.mem_singleton_self k))
    | cons k J hk hne ih =>
      rw [Finset.sum_cons]
      have h1 := one k (hJ (Finset.mem_cons_self k J))
      have h2 := ih (fun x hx => hJ (Finset.mem_cons_of_mem hx))
      exact ⟨add_pos h1.1 h2.1, TR_add hs hcs h1.1 h2.1 h1.2 h2.2⟩
  exact (this I (Finset.Subset.refl _) hI).2

end Erdos634.Draft.Wk104
