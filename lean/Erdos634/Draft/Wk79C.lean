import Erdos634.Draft.Wk79B
import Erdos634.Draft.LaczFormal4a

/-!
# Wk79C: DCG 19 Proposition 1, steps (b), (c): the chain of `n` similar strips and the dissection into `3 n |F|` similar triangles

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich,
DCG 19 (1998) 411-425, proof of Proposition 1.

The print's points `P_i`, `Q_i` on the legs are explicit here: with `r = ((b - 2hc)/b)^(1/n)`, `G_i = Σ_{j<i} r^j` and `d = h / G_n`
the cuts are at heights `y_i = d G_i`, and the `i`-th strip is the image of the model strip `trapCoords c b d` under the
homothety of ratio `r^i` followed by the translation by `(y_i c, y_i)`.
-/

namespace Erdos634.Draft.Wk79

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 Erdos634.CertCoord
open Erdos634.Draft.LaczFormal.RG Erdos634.RegionDissection
open scoped RealInnerProductSpace

/-- the common ratio of the chain -/
noncomputable def rr (c b h : ℝ) (n : ℕ) : ℝ := ((b - 2 * h * c) / b) ^ ((n : ℝ)⁻¹)

/-- geometric sums -/
noncomputable def Gs (c b h : ℝ) (n i : ℕ) : ℝ := ∑ j ∈ Finset.range i, rr c b h n ^ j

/-- height of the model strip -/
noncomputable def dd (c b h : ℝ) (n : ℕ) : ℝ := h / Gs c b h n n

/-- the `i`-th cut height -/
noncomputable def yy (c b h : ℝ) (n i : ℕ) : ℝ := dd c b h n * Gs c b h n i

structure Model (c b h : ℝ) : Prop where
  hh : 0 < h
  hb : 0 < b
  ha : 0 < b - 2 * h * c

variable {c b h : ℝ}

theorem rr_pos (M : Model c b h) (n : ℕ) : 0 < rr c b h n := Real.rpow_pos_of_pos (div_pos M.ha M.hb) _

theorem rr_pow (M : Model c b h) {n : ℕ} (hn : n ≠ 0) : rr c b h n ^ n = (b - 2 * h * c) / b :=
  Real.rpow_inv_natCast_pow (div_pos M.ha M.hb).le hn

theorem Gs_succ (n i : ℕ) : Gs c b h n (i + 1) = Gs c b h n i + rr c b h n ^ i := by
  unfold Gs; rw [Finset.sum_range_succ]

theorem Gs_mono (M : Model c b h) (n : ℕ) {i j : ℕ} (hij : i ≤ j) : Gs c b h n i ≤ Gs c b h n j := by
  unfold Gs
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun _ _ _ => ?_)
  exact (pow_pos (rr_pos M n) _).le

/-- the lower bound `G_n ≥ n · min 1 (a/b)`: all the powers `r^j`, `j ≤ n`, lie between `1` and `a/b` -/
theorem Gs_lower (M : Model c b h) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * min 1 ((b - 2 * h * c) / b) ≤ Gs c b h n n := by
  have hr := rr_pos M n
  have hterm : ∀ j ∈ Finset.range n, min 1 ((b - 2 * h * c) / b) ≤ rr c b h n ^ j := by
    intro j hj
    rcases le_total 1 (rr c b h n) with h1 | h1
    · exact (min_le_left _ _).trans (one_le_pow₀ h1)
    · refine (min_le_right _ _).trans ?_
      rw [← rr_pow M hn]
      exact pow_le_pow_of_le_one hr.le h1 (Finset.mem_range.mp hj).le
  have := Finset.card_nsmul_le_sum (Finset.range n) (fun j => rr c b h n ^ j) _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at this
  exact this

theorem Gs_pos (M : Model c b h) {n : ℕ} (hn : n ≠ 0) : 0 < Gs c b h n n := by
  refine lt_of_lt_of_le ?_ (Gs_lower M hn)
  have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact mul_pos this (lt_min one_pos (div_pos M.ha M.hb))

theorem dd_pos (M : Model c b h) {n : ℕ} (hn : n ≠ 0) : 0 < dd c b h n := div_pos M.hh (Gs_pos M hn)

/-- the model strip height tends to zero -/
theorem dd_small (M : Model c b h) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, n ≠ 0 ∧ dd c b h n < η := by
  set m := min 1 ((b - 2 * h * c) / b) with hm
  have hm0 : 0 < m := lt_min one_pos (div_pos M.ha M.hb)
  obtain ⟨n, hn⟩ := exists_nat_gt (h / (η * m))
  have hηm : 0 < η * m := mul_pos hη hm0
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos M.hh hηm) hn
  have hn' : n ≠ 0 := by
    intro e; rw [e] at hn0; simp at hn0
  refine ⟨n, hn', ?_⟩
  unfold dd
  rw [div_lt_iff₀ (Gs_pos M hn')]
  rw [div_lt_iff₀ hηm] at hn
  have h1 : (n : ℝ) * (η * m) ≤ η * Gs c b h n n := by
    have := mul_le_mul_of_nonneg_left (Gs_lower M hn') hη.le
    rw [← hm] at this
    linarith
  linarith

theorem yy_succ (n i : ℕ) : yy c b h n (i + 1) = yy c b h n i + dd c b h n * rr c b h n ^ i := by
  unfold yy; rw [Gs_succ]; ring

theorem yy_zero (n : ℕ) : yy c b h n 0 = 0 := by simp [yy, Gs]

theorem yy_top (M : Model c b h) {n : ℕ} (hn : n ≠ 0) : yy c b h n n = h := by
  unfold yy dd
  exact div_mul_cancel₀ _ (Gs_pos M hn).ne'

theorem yy_mono (M : Model c b h) {n : ℕ} (hn : n ≠ 0) {i j : ℕ} (hij : i ≤ j) : yy c b h n i ≤ yy c b h n j :=
  mul_le_mul_of_nonneg_left (Gs_mono M n hij) (dd_pos M hn).le

/-- **similarity of the strips**: the width at height `y_i` is `b r^i` -/
theorem width (M : Model c b h) {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    b - 2 * yy c b h n i * c = b * rr c b h n ^ i := by
  have hS := Gs_pos M hn
  have hgeo : ∀ m : ℕ, Gs c b h n m * (rr c b h n - 1) = rr c b h n ^ m - 1 := fun m => geom_sum_mul _ _
  have hb := M.hb.ne'
  have htop : 2 * h * c = b * (1 - rr c b h n ^ n) := by
    rw [rr_pow M hn]; field_simp; ring
  have hdc : 2 * dd c b h n * c = b * (1 - rr c b h n) := by
    have h1 : 2 * h * c = (b * (1 - rr c b h n)) * Gs c b h n n := by
      rw [htop]
      linear_combination b * hgeo n
    unfold dd
    have h2 : 2 * (h / Gs c b h n n) * c = 2 * h * c / Gs c b h n n := by ring
    rw [h2, h1, mul_div_cancel_right₀ _ hS.ne']
  unfold yy
  linear_combination (-(Gs c b h n i)) * hdc + b * hgeo i

/-- the `i`-th strip in frame coordinates -/
def strip (c b h : ℝ) (n i : ℕ) : Set (ℝ × ℝ) :=
  {q | yy c b h n i ≤ q.2 ∧ q.2 ≤ yy c b h n (i + 1) ∧ q.2 * c ≤ q.1 ∧ q.1 ≤ b - q.2 * c}

/-- the placement of the model strip -/
noncomputable def sig (c b h : ℝ) (n i : ℕ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (yy c b h n i * c + rr c b h n ^ i * q.1, yy c b h n i + rr c b h n ^ i * q.2)

theorem image_sig (M : Model c b h) {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    sig c b h n i '' trapCoords c b (dd c b h n) = strip c b h n i := by
  have hr : 0 < rr c b h n ^ i := pow_pos (rr_pos M n) i
  have hw := width M hn i
  have hs := yy_succ (c := c) (b := b) (h := h) n i
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨q1, q2⟩, ⟨h1, h2, h3, h4⟩, e⟩
    simp only [sig, Prod.mk.injEq] at e
    obtain ⟨ex, ey⟩ := e
    simp only at h1 h2 h3 h4
    have e1 := mul_nonneg hr.le h1
    have e2 := mul_le_mul_of_nonneg_left h2 hr.le
    have e3 := mul_le_mul_of_nonneg_left h3 hr.le
    have e4 := mul_le_mul_of_nonneg_left h4 hr.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only
    · linarith
    · linarith [mul_comm (dd c b h n) (rr c b h n ^ i)]
    · rw [← ex, ← ey]; linear_combination e3
    · rw [← ex, ← ey]; linear_combination e4 - hw
  · rintro ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    refine ⟨((x - yy c b h n i * c) / rr c b h n ^ i, (y - yy c b h n i) / rr c b h n ^ i), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) hr.le
    · simp only; rw [div_le_iff₀ hr]; linarith
    · simp only; rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ hr.le; linear_combination h3
    · simp only
      rw [div_mul_eq_mul_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hr]
      linear_combination h4 + hw
    · simp only [sig, Prod.mk.injEq]
      constructor <;> field_simp <;> ring

theorem strip_subset (M : Model c b h) {n : ℕ} (hn : n ≠ 0) {i : ℕ} (hi : i < n) :
    strip c b h n i ⊆ trapCoords c b h := by
  rintro q ⟨h1, h2, h3, h4⟩
  have z0 : 0 ≤ yy c b h n i := by
    have := yy_mono M hn (Nat.zero_le i); rwa [yy_zero] at this
  have z1 : yy c b h n (i + 1) ≤ h := by
    have := yy_mono M hn (Nat.succ_le_of_lt hi); rwa [yy_top M hn] at this
  exact ⟨by linarith, by linarith, h3, h4⟩

theorem strip_cover (M : Model c b h) {n : ℕ} (hn : n ≠ 0) :
    (⋃ i : Fin n, strip c b h n i) = trapCoords c b h := by
  refine Set.Subset.antisymm (Set.iUnion_subset (fun i => strip_subset M hn i.2)) ?_
  rintro q ⟨h1, h2, h3, h4⟩
  have key : ∀ m : ℕ, 0 < m → q.2 ≤ yy c b h n m → ∃ i < m, yy c b h n i ≤ q.2 ∧ q.2 ≤ yy c b h n (i + 1) := by
    intro m
    induction m with
    | zero => intro hm; exact absurd hm (lt_irrefl _)
    | succ m ih =>
      intro _ hle
      by_cases hc : yy c b h n m ≤ q.2
      · exact ⟨m, Nat.lt_succ_self _, hc, hle⟩
      · have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with e | e
          · exact absurd (by rw [e, yy_zero]; exact h1) hc
          · exact e
        obtain ⟨i, hi, hii⟩ := ih hm0 (not_le.mp hc).le
        exact ⟨i, Nat.lt_succ_of_lt hi, hii⟩
  obtain ⟨i, hi, hl, hu⟩ := key n (Nat.pos_of_ne_zero hn) (by rw [yy_top M hn]; exact h2)
  exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hl, hu, h3, h4⟩

/-! ### the placed tiles -/

theorem fr_sig (F : Frame) (O : Plane) (t : ℝ) (c b h : ℝ) (n i : ℕ) (q : ℝ × ℝ) :
    fr O F.u F.v t (sig c b h n i q)
      = fr (fr O F.u F.v t (yy c b h n i * c, yy c b h n i)) F.u F.v (t * rr c b h n ^ i) q := by
  unfold fr sig
  simp only
  module

theorem img_strip (M : Model c b h) {n : ℕ} (hn : n ≠ 0) (i : ℕ) (F : Frame) (O : Plane) (t : ℝ) :
    img F (fr O F.u F.v t (yy c b h n i * c, yy c b h n i)) (t * rr c b h n ^ i) (trapCoords c b (dd c b h n))
      = img F O t (strip c b h n i) := by
  unfold img
  rw [← image_sig M hn i, Set.image_image]
  refine Set.image_congr (fun q _ => ?_)
  exact (fr_sig F O t c b h n i q).symm

/-- tile `k` of strip `i` of the trapezoid placed by `(F, O, t)` -/
noncomputable def tile3 (M : Model c b h) {n : ℕ} {p : ℝ} (H : Split c b (dd c b h n) p)
    (F : Frame) (O : Plane) {t : ℝ} (ht : 0 < t) (i : ℕ) (k : Fin 3) : Tri :=
  tri F (fr O F.u F.v t (yy c b h n i * c, yy c b h n i)) (s := t * rr c b h n ^ i)
    (mul_pos ht (pow_pos (rr_pos M n) i)).ne' H k

theorem tile3_cover_strip (M : Model c b h) {n : ℕ} (hn : n ≠ 0) {p : ℝ} (H : Split c b (dd c b h n) p)
    (F : Frame) (O : Plane) {t : ℝ} (ht : 0 < t) (i : ℕ) :
    (⋃ k, (tile3 M H F O ht i k).carrier) = img F O t (strip c b h n i) := by
  rw [← img_strip M hn i F O t]
  exact tri_cover _ _ _ H

theorem tile3_cover (M : Model c b h) {n : ℕ} (hn : n ≠ 0) {p : ℝ} (H : Split c b (dd c b h n) p)
    (F : Frame) (O : Plane) {t : ℝ} (ht : 0 < t) :
    (⋃ i : Fin n, ⋃ k, (tile3 M H F O ht i k).carrier) = img F O t (trapCoords c b h) := by
  simp_rw [tile3_cover_strip M hn H F O ht]
  unfold img
  rw [← strip_cover M hn, Set.image_iUnion]

theorem tile3_disjoint (M : Model c b h) {n : ℕ} (hn : n ≠ 0) {p : ℝ} (H : Split c b (dd c b h n) p)
    (F : Frame) (O : Plane) {t : ℝ} (ht : 0 < t) (i j : ℕ) (k l : Fin 3) (hne : i ≠ j ∨ k ≠ l) :
    Disjoint (interior (tile3 M H F O ht i k).carrier) (interior (tile3 M H F O ht j l).carrier) := by
  have main : ∀ (i j : ℕ) (k l : Fin 3), i < j →
      Disjoint (interior (tile3 M H F O ht i k).carrier) (interior (tile3 M H F O ht j l).carrier) := by
    intro i j k l hij
    have sub : ∀ (i : ℕ) (k : Fin 3), (tile3 M H F O ht i k).carrier ⊆ img F O t (strip c b h n i) := by
      intro i k
      rw [← tile3_cover_strip M hn H F O ht i]
      exact Set.subset_iUnion (fun k => (tile3 M H F O ht i k).carrier) k
    have hm : (0 : ℝ) • F.u + (1 : ℝ) • F.v ≠ 0 := by
      intro e
      have : ⟪(0 : ℝ) • F.u + (1 : ℝ) • F.v, F.v⟫ = 1 := by
        rw [zero_smul, zero_add, one_smul, real_inner_self_eq_norm_sq, F.hv, one_pow]
      rw [e, inner_zero_left] at this
      exact zero_ne_one this
    refine disjoint_interior_of_halfplanes hm
      (r := ⟪(0 : ℝ) • F.u + (1 : ℝ) • F.v, O⟫ + t * yy c b h n (i + 1)) ?_ ?_
    · intro z hz
      obtain ⟨q, hq, rfl⟩ := sub i k hz
      show ⟪_, fr O F.u F.v t q⟫ ≤ _
      rw [inner_fr]
      have := mul_le_mul_of_nonneg_left hq.2.1 ht.le
      linarith
    · intro z hz
      obtain ⟨q, hq, rfl⟩ := sub j l hz
      show _ ≤ ⟪_, fr O F.u F.v t q⟫
      rw [inner_fr]
      have := mul_le_mul_of_nonneg_left ((yy_mono M hn (Nat.succ_le_of_lt hij)).trans hq.1) ht.le
      linarith
  by_cases hij : i = j
  · subst hij
    have hkl : k ≠ l := by
      rcases hne with h | h
      · exact absurd rfl h
      · exact h
    exact tri_disjoint F _ (mul_pos ht (pow_pos (rr_pos M n) i)) H hkl
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact main i j k l h
    · exact (main j i l k h).symm

/-- the plane image of a scaled frame region -/
theorem frImg_eq_img (F : Frame) (O : Plane) {t : ℝ} (ht : 0 < t) (c b h : ℝ) :
    frImg O F.u F.v (trapCoords c (t * b) (t * h)) = img F O t (trapCoords c b h) := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    have e : t • (t⁻¹ • q) = q := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [← e] at hq
    refine ⟨t⁻¹ • q, (trapCoords_smul ht _).mp hq, ?_⟩
    unfold fr
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, one_mul]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨t • q, (trapCoords_smul ht q).mpr hq, ?_⟩
    simp only [fr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

/-- **the dissection**: a finite union of copies (similar to one model trapezoid `(c, b, h)`) with disjoint interiors is
dissected, for every `n ≠ 0` and every split point of the model strip, into `3 n |𝔽|` triangles similar to `DAP` -/
theorem dissection (M : Model c b h) {n : ℕ} (hn : n ≠ 0) {p : ℝ} (H : Split c b (dd c b h n) p)
    (𝔽 : Finset (Set Plane)) (h𝔽 : ∀ T ∈ 𝔽, SimTrap c b h T)
    (hdis : ∀ T ∈ 𝔽, ∀ T' ∈ 𝔽, T ≠ T' → Disjoint (interior T) (interior T')) :
    ∃ D : SimRD (𝔽.card * n * 3), D.region = ⋃₀ (𝔽 : Set (Set Plane)) ∧ D.model = model H := by
  classical
  have hrep : ∀ T : 𝔽, ∃ (F : Frame) (O : Plane) (t : ℝ), 0 < t ∧ (T : Set Plane) = img F O t (trapCoords c b h) := by
    intro T
    obtain ⟨O, u, v, t, ht, hu, hv, huv, e⟩ := h𝔽 T.1 T.2
    refine ⟨⟨u, v, hu, hv, huv⟩, O, t, ht, ?_⟩
    rw [e]
    exact frImg_eq_img ⟨u, v, hu, hv, huv⟩ O ht c b h
  choose F O t ht himg using hrep
  have hcard : Fintype.card ((𝔽 × Fin n) × Fin 3) = 𝔽.card * n * 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
  let e : Fin (𝔽.card * n * 3) ≃ (𝔽 × Fin n) × Fin 3 := (Fintype.equivFinOfCardEq hcard).symm
  let tl : (𝔽 × Fin n) × Fin 3 → Tri := fun x => tile3 M H (F x.1.1) (O x.1.1) (ht x.1.1) x.1.2 x.2
  have hunion : ∀ T : 𝔽, (⋃ i : Fin n, ⋃ k, (tl ((T, i), k)).carrier) = (T : Set Plane) := by
    intro T
    rw [himg T]
    exact tile3_cover M hn H (F T) (O T) (ht T)
  have hsub : ∀ x, (tl x).carrier ⊆ (x.1.1 : Set Plane) := by
    rintro ⟨⟨T, i⟩, k⟩
    rw [← hunion T]
    exact Set.subset_iUnion_of_subset i (Set.subset_iUnion (fun k => (tl ((T, i), k)).carrier) k)
  have hpair : Pairwise fun x y => Disjoint (interior (tl x).carrier) (interior (tl y).carrier) := by
    rintro ⟨⟨T, i⟩, k⟩ ⟨⟨T', j⟩, l⟩ hne
    by_cases hT : T = T'
    · subst hT
      refine tile3_disjoint M hn H (F T) (O T) (ht T) i j k l ?_
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have : i = j := Fin.ext hcon.1
      exact hne (by rw [this, hcon.2])
    · have hTT : (T : Set Plane) ≠ (T' : Set Plane) := fun e => hT (Subtype.ext e)
      exact (hdis T.1 T.2 T'.1 T'.2 hTT).mono (interior_mono (hsub ((T, i), k))) (interior_mono (hsub ((T', j), l)))
  refine ⟨{ region := ⋃₀ (𝔽 : Set (Set Plane))
            tile := fun m => tl (e m)
            covers := ?_
            interiors_disjoint := ?_
            model := model H
            angles_match := ?_ }, rfl, rfl⟩
  · rw [e.surjective.iUnion_comp (fun x => (tl x).carrier)]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
      exact ⟨x.1.1, x.1.1.2, hsub x hx⟩
    · rintro ⟨T, hT, hz⟩
      have hz' : z ∈ ((⟨T, hT⟩ : 𝔽) : Set Plane) := hz
      rw [← hunion ⟨T, hT⟩] at hz'
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz'
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi
      exact Set.mem_iUnion.mpr ⟨((⟨T, hT⟩, i), k), hk⟩
  · intro i j hij
    exact hpair (fun h => hij (e.injective h))
  · intro m
    refine ⟨Equiv.refl _, fun v => ?_⟩
    exact tri_angles _ _ (mul_pos (ht _) (pow_pos (rr_pos M n) _)) H _ v

end Erdos634.Draft.Wk79
