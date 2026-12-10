import Erdos634.Draft.Wk52A

/-!
# Wk52B: the near zone of the side and the zig-zag inside it (DCG 19 Lemma 7, atom R5s, part B)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`Nbd B r` = points within `r` of the closed side `[V_0, V_1]`.  `seg_near`: `Nbd B r` is stable under segments.  The vertices `X_j`, `W_j` (`j <= m`) of the zig-zag are within `5 l` of the point `P_j` of the side
(`bq <= 3 l`, `bq - 2 l cos <= 5 l`), so every zig-zag edge, `[V_1, U_2]` and `[V_0, U_1]` lie in `Nbd B (5 l)` and, under `SmallOK B m M` (the `6 l` neighbourhood misses `Kset`), miss the edges `K`.
`zg B m k` is the `k`-th zig-zag vertex `zig (V_0) (uB B gamma) (l) gamma k`; `newV_zg`: `newV B m k = zg B m k` for `k < 2 m`.
-/

namespace Erdos634.Draft.Wk52

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

/-- points within `r` of the closed side `V_0 V_1` -/
def Nbd (B : PolyA γ δ) (r : ℝ) : Set Plane := {z | ∃ p ∈ segment ℝ (B.P.v 0) (B.P.v 1), dist z p ≤ r}

/-- the `k`-th vertex of the zig-zag -/
noncomputable def zg (B : PolyA γ δ) (m k : ℕ) : Plane := zig (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ k

theorem newV_zg (B : PolyA γ δ) {m k : ℕ} (hk : k < 2 * m) : newV B m k = zg B m k := newV_lt B hk

theorem Nbd_mono {r s : ℝ} (h : r ≤ s) : Nbd B r ⊆ Nbd B s := fun _ ⟨p, hp, hd⟩ => ⟨p, hp, hd.trans h⟩

theorem seg_near {r : ℝ} {a b : Plane} (ha : a ∈ Nbd B r) (hb : b ∈ Nbd B r) : segment ℝ a b ⊆ Nbd B r := by
  intro z hz
  obtain ⟨p, hp, hap⟩ := ha
  obtain ⟨q, hq, hbq⟩ := hb
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  refine ⟨s • p + t • q, (convex_segment _ _) hp hq hs ht hst, ?_⟩
  rw [dist_eq_norm] at hap hbq ⊢
  have e : s • a + t • b - (s • p + t • q) = s • (a - p) + t • (b - q) := by module
  rw [e]
  calc ‖s • (a - p) + t • (b - q)‖ ≤ ‖s • (a - p)‖ + ‖t • (b - q)‖ := norm_add_le _ _
    _ = s * ‖a - p‖ + t * ‖b - q‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    _ ≤ s * r + t * r := by gcongr
    _ = r := by rw [← add_mul, hst, one_mul]

theorem side_sub_Nbd (hr : 0 ≤ r) : segment ℝ (B.P.v 0) (B.P.v 1) ⊆ Nbd B r :=
  fun p hp => ⟨p, hp, by simpa using hr⟩

theorem bq_le (H : RedOK B y t m) : bq (‖eB B‖ / m) γ ≤ 5 * ell B m := by
  have hl : 0 < ‖eB B‖ / m := ell_pos H
  have h1 := Real.sin_le_one γ
  have h2 := Real.abs_cos_le_one γ
  unfold bq ell
  have : Real.sin γ + 2 * |Real.cos γ| ≤ 5 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this hl.le]

theorem bqW_le (H : RedOK B y t m) : bq (‖eB B‖ / m) γ - 2 * (‖eB B‖ / m) * Real.cos γ ≤ 5 * ell B m := by
  have hl : 0 < ‖eB B‖ / m := ell_pos H
  have h1 := Real.sin_le_one γ
  have h2 := abs_le.1 (Real.abs_cos_le_one γ)
  have h3 := Real.abs_cos_le_one γ
  unfold bq ell
  have : Real.sin γ + 2 * |Real.cos γ| - 2 * Real.cos γ ≤ 5 := by linarith [h2.1]
  nlinarith [mul_le_mul_of_nonneg_left this hl.le]

theorem zX_near (H : RedOK B y t m) {j : ℕ} (hj : j ≤ m) :
    zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j ∈ Nbd B (5 * ell B m) := by
  refine ⟨zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j, zP_mem_side H hj, ?_⟩
  rw [zX_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, uB_norm B, mul_one, Real.norm_of_nonneg (bq_pos (ell_pos H) H.std.1 (gamma_lt_pi H)).le]
  exact bq_le H

theorem zW_near (H : RedOK B y t m) {j : ℕ} (hj : j ≤ m) :
    zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j ∈ Nbd B (5 * ell B m) := by
  refine ⟨zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j, zP_mem_side H hj, ?_⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H)
  have hp : 0 ≤ bq (‖eB B‖ / m) γ - 2 * (‖eB B‖ / m) * Real.cos γ :=
    (mul_pos (ell_pos H) hs).le.trans (short_pos (ell_pos H) H.std.1 (gamma_lt_pi H))
  rw [zW_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, uB_norm B, mul_one, Real.norm_of_nonneg hp]
  exact bqW_le H

theorem zg_near (H : RedOK B y t m) {k : ℕ} (hk : k < 2 * m) : zg B m k ∈ Nbd B (5 * ell B m) := by
  unfold zg
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [zig_even]; exact zX_near H (by omega)
  · rw [zig_odd]; exact zW_near H (by omega)

theorem Zseg_near (H : RedOK B y t m) {k : ℕ} (hk : k + 1 < 2 * m) : segment ℝ (zg B m k) (zg B m (k + 1)) ⊆ Nbd B (5 * ell B m) :=
  seg_near (zg_near H (by omega)) (zg_near H hk)

theorem V1U2_near (H : RedOK B y t m) : segment ℝ (B.P.v 1) (zg B m (2 * m - 1)) ⊆ Nbd B (5 * ell B m) := by
  have hl : 0 < ell B m := ell_pos H
  exact seg_near (side_sub_Nbd (by positivity) (right_mem_segment ℝ _ _)) (zg_near H (by have := H.hm; omega))

theorem V0U1_near (H : RedOK B y t m) : segment ℝ (B.P.v 0) (zg B m 0) ⊆ Nbd B (5 * ell B m) := by
  have hl : 0 < ell B m := ell_pos H
  exact seg_near (side_sub_Nbd (by positivity) (left_mem_segment ℝ _ _)) (zg_near H (by have := H.hm; omega))

/-- under `SmallOK` the `5 l` neighbourhood of the side misses the edges `K` -/
theorem Nbd_miss_K (H : RedOK B y t m) {M : ℕ} (hS : SmallOK B m M) {z : Plane} (hz : z ∈ Nbd B (5 * ell B m)) : z ∉ Kset B M := by
  have hl : 0 < ell B m := ell_pos H
  exact hS z (Nbd_mono (by linarith) hz)

end

end Erdos634.Draft.Wk52
