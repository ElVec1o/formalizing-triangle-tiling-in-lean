import Mathlib
import Erdos634.Draft.BeesonMap18f

/-!
# Beeson (arXiv 1206.1974 v7) Lemma 11.14 without the Lemma 11.13 hypothesis

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemmas 11.11, 11.13, 11.14), Beeson-Rosu, Beeson-Zhang,
Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Status of the two geometric hypotheses of `BeesonMap18f.l11_14_of_tiling` (recorded 2026-10-24):

* Lemma 11.13 (`q, r >= 1`): `r >= 1` and `q >= 1` on the BASE are proved (`side_has_c_step`, `side_has_b_step`), but the printed
  statement is about `X` (the legs) and on a leg the apex `B` (angle `alpha+beta`) can host a `beta`, so the printed pigeonhole is
  tight (printed gap, ISO_ROWS.md).  Hence 11.13 is NOT discharged as printed.  What is proved here instead is that
  Lemma 11.14 does not need it: the set `pbtw N` of possible boundary tilings with `q, r >= 0` (hence containing the
  printed set `pbt N`) is still finite (`pbtw_finite`), and `l11_14_of_tiling_w` (new name) drops the hypothesis `h1113`.
  This gives a weaker finite set than the printed one (`pbt_subset_pbtw`), NOT the printed Lemma 11.14 sharpening.
* Lemma 11.11 (`4(p+q+r) < N+1`): needs Lemmas 11.9/11.10 with a printed gap (ISO_ROWS.md); remains a hypothesis.
-/

namespace Erdos634.Draft.BeesonMap18g
open Erdos634.Draft.BeesonMap18f

/-- possible boundary tilings with `q, r >= 0` (Lemma 11.13 dropped), `N >= 1`. -/
def pbtw (N : ℤ) (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Prop :=
  match x with
  | (k, m, p, q, r, u, v, w) =>
    1 ≤ N ∧ 0 < k ∧ k < m ∧ m < 2 * k ∧ Int.gcd k m = 1 ∧ 16 * m < 16 * N + (N + 1) ^ 2 ∧
    0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 4 * (p + q + r) < N + 1 ∧
    (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2) ∧
    (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) * (u * k ^ 2 + v * (m ^ 2 - k ^ 2) + w * (m * k))
      = N * (m ^ 2 - k ^ 2) * (m * k)

instance (N : ℤ) : DecidablePred (pbtw N) := fun x => by
  obtain ⟨k, m, p, q, r, u, v, w⟩ := x
  unfold pbtw
  infer_instance

theorem pbt_subset_pbtw {N : ℕ} (hN : 1 ≤ N) {x} (h : pbt N x) : pbtw N x := by
  obtain ⟨k, m, p, q, r, u, v, w⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨by exact_mod_cast hN, h1, h2, h3, h4, h5, h6, by omega, by omega, h9, h10, h11, h12, h13, h14⟩

set_option maxHeartbeats 1600000 in
theorem pbtw_bounds {N : ℕ} {k m p q r u v w : ℤ} (h : pbtw N (k, m, p, q, r, u, v, w)) :
    (k, m, p, q, r, u, v, w) ∈ box N := by
  obtain ⟨hN, hk, hkm, hm2, -, hm, hp, hq, hr, hu, hv, hw, h11, hX, hXY⟩ := h
  have hB : m ≤ bB N := by unfold bB; linarith
  have hpN : p ≤ N := by linarith
  have hqN : q ≤ N := by linarith
  have hrN : r ≤ N := by linarith
  have hb1 : 1 ≤ m ^ 2 - k ^ 2 := by nlinarith
  have ha1 : 1 ≤ k ^ 2 := by nlinarith
  have hc1 : 1 ≤ m * k := by nlinarith
  set a := k ^ 2 with ha
  set b := m ^ 2 - k ^ 2 with hb
  set c := m * k with hc
  have hm0 : 0 < m := by omega
  have hbB : b ≤ (bB N) ^ 2 := by
    have : b ≤ m ^ 2 := by nlinarith
    calc b ≤ m ^ 2 := this
      _ ≤ (bB N) ^ 2 := by nlinarith
  have hcB : c ≤ (bB N) ^ 2 := by
    have : c ≤ m ^ 2 := by nlinarith
    calc c ≤ m ^ 2 := this
      _ ≤ (bB N) ^ 2 := by nlinarith
  have hX0 : 0 ≤ p * a + q * b + r * c := by
    have h1 : 0 ≤ p * a := mul_nonneg hp (by omega)
    have h2 : 0 ≤ q * b := mul_nonneg hq (by omega)
    have h3 : 0 ≤ r * c := mul_nonneg (by omega) (by omega)
    linarith
  have hX1 : 1 ≤ p * a + q * b + r * c := by
    by_contra hcon
    have h0 : p * a + q * b + r * c = 0 := by omega
    rw [h0] at hX
    have hNp : (0:ℤ) < N := by omega
    have hap : 0 < a := by omega
    have hbp : 0 < b := by omega
    have : 0 < (N:ℤ) * a * b := mul_pos (mul_pos hNp hap) hbp
    have h00 : ((0:ℤ)) ^ 2 = 0 := by norm_num
    omega
  set Y := u * a + v * b + w * c with hY
  have hY0 : 0 ≤ Y := by
    have := mul_nonneg hu (show (0:ℤ) ≤ a by omega)
    have := mul_nonneg hv (show (0:ℤ) ≤ b by omega)
    have := mul_nonneg hw (show (0:ℤ) ≤ c by omega)
    linarith
  have hYle : Y ≤ N * b * c := by
    have : 1 * Y ≤ (p * a + q * b + r * c) * Y := mul_le_mul_of_nonneg_right hX1 hY0
    rw [one_mul, hXY] at this; exact this
  have hbc : b * c ≤ (bB N) ^ 4 := by
    have h0 : 0 ≤ b := by omega
    have h0' : 0 ≤ c := by omega
    calc b * c ≤ (bB N) ^ 2 * (bB N) ^ 2 := mul_le_mul hbB hcB h0' (by positivity)
      _ = (bB N) ^ 4 := by ring
  have hYC : Y ≤ bC N := by
    unfold bC
    calc Y ≤ N * b * c := hYle
      _ = N * (b * c) := by ring
      _ ≤ N * (bB N) ^ 4 := by
        apply mul_le_mul_of_nonneg_left hbc (by positivity)
  have hu' : u ≤ bC N := by
    have : u * a ≥ u := by have := mul_le_mul_of_nonneg_left ha1 hu; linarith
    have : v * b ≥ 0 := mul_nonneg hv (by omega)
    have : w * c ≥ 0 := mul_nonneg hw (by omega)
    linarith
  have hv' : v ≤ bC N := by
    have : v * b ≥ v := by have := mul_le_mul_of_nonneg_left hb1 hv; linarith
    have : u * a ≥ 0 := mul_nonneg hu (by omega)
    have : w * c ≥ 0 := mul_nonneg hw (by omega)
    linarith
  have hw' : w ≤ bC N := by
    have : w * c ≥ w := by have := mul_le_mul_of_nonneg_left hc1 hw; linarith
    have : u * a ≥ 0 := mul_nonneg hu (by omega)
    have : v * b ≥ 0 := mul_nonneg hv (by omega)
    linarith
  unfold box
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, hB⟩, ⟨hp, hpN⟩, ⟨hq, hqN⟩, ⟨hr, hrN⟩, ⟨hu, hu'⟩, ⟨hv, hv'⟩, ⟨hw, hw'⟩⟩

/-- the finite set of weak possible boundary tilings. -/
noncomputable def btFinsetW (N : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := (box N).filter (pbtw N)

theorem mem_btFinsetW {N : ℕ} {x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ} : x ∈ btFinsetW N ↔ pbtw N x := by
  unfold btFinsetW
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨k, m, p, q, r, u, v, w⟩ := x
    exact ⟨pbtw_bounds h, h⟩

theorem pbtw_finite (N : ℕ) : {x | pbtw N x}.Finite := by
  apply (btFinsetW N).finite_toSet.subset
  intro x hx
  exact mem_btFinsetW.mpr hx

/-- **Lemma 11.14 (weak form, no Lemma 11.13)**: finite tile set and finite representation sets covering every
`pbtw` datum (a superset of the printed possible boundary tilings). -/
theorem l11_14_w (N : ℕ) :
    ∃ (Δ : Finset (ℤ × ℤ × ℤ)) (R : (ℤ × ℤ × ℤ) → Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
      ∀ k m p q r u v w : ℤ, pbtw N (k, m, p, q, r, u, v, w) →
        (k ^ 2, m ^ 2 - k ^ 2, m * k) ∈ Δ ∧
        ((p, q, r), (u, v, w)) ∈ R (k ^ 2, m ^ 2 - k ^ 2, m * k) := by
  classical
  refine ⟨(btFinsetW N).image tileOf,
    fun t => ((btFinsetW N).filter (fun x => tileOf x = t)).image repOf, ?_⟩
  intro k m p q r u v w h
  have hx : (k, m, p, q, r, u, v, w) ∈ btFinsetW N := mem_btFinsetW.mpr h
  refine ⟨Finset.mem_image.mpr ⟨(k, m, p, q, r, u, v, w), hx, rfl⟩, Finset.mem_image.mpr ⟨(k, m, p, q, r, u, v, w), ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨hx, rfl⟩

/-- tiling data version: as `BeesonMap18f.l11_14_of_tiling` but WITHOUT the Lemma 11.13 hypothesis `1 ≤ q ∧ 1 ≤ r`
(only `0 ≤ q, r`, true for any boundary count); remaining geometric hypotheses: Lemma 11.2 and Lemma 11.11. -/
theorem l11_14_of_tiling_w (N : ℕ) (hN : 1 ≤ N) (k m p q r u v w X Y : ℤ)
    (h112 : 0 < k ∧ k < m ∧ m < 2 * k ∧ Int.gcd k m = 1)
    (h1111 : 4 * (p + q + r) < N + 1 ∧ 0 ≤ p)
    (hqr : 0 ≤ q ∧ 0 ≤ r)
    (h1112 : 16 * m < 16 * N + (N + 1) ^ 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hX : X = p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k))
    (hA : X ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2))
    (hY : Y = u * k ^ 2 + v * (m ^ 2 - k ^ 2) + w * (m * k))
    (hXY : X * Y = N * (m ^ 2 - k ^ 2) * (m * k)) :
    (k, m, p, q, r, u, v, w) ∈ btFinsetW N := by
  rw [mem_btFinsetW]
  subst hX hY
  exact ⟨by exact_mod_cast hN, h112.1, h112.2.1, h112.2.2.1, h112.2.2.2, h1112, h1111.2, hqr.1, hqr.2, hu, hv, hw,
    h1111.1, hA, hXY⟩

/-- witness for the hypotheses (N = 20, tile (4,5,6), X = 20, Y = 30). -/
theorem wit_pbtw_20 : pbtw 20 (2, 3, 1, 2, 1, 3, 0, 3) :=
  pbt_subset_pbtw (N := 20) (by norm_num) wit_pbt_20

/-- the weak set is nonempty at N = 20 (membership via `mem_btFinsetW`, stated for the tuple). -/
theorem wit_l11_14_w_20 (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (hx : x = (2, 3, 1, 2, 1, 3, 0, 3)) :
    x ∈ btFinsetW 20 := by
  rw [mem_btFinsetW, hx]; exact wit_pbtw_20

end Erdos634.Draft.BeesonMap18g

#print axioms Erdos634.Draft.BeesonMap18g.l11_14_w
#print axioms Erdos634.Draft.BeesonMap18g.l11_14_of_tiling_w
