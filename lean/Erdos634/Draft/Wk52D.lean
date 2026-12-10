import Erdos634.Draft.Wk52C

/-!
# Wk52D: pairs of edges of the reduced polygon that need no information about the unchanged edges (DCG 19 Lemma 7, atom R5s, part D)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
Edge families of `A'`: `Z k = [zg k, zg (k+1)]` (zig-zag), `E2 = [U_2, V_2]`, `E4 = [V_{N-1}, U_1]`, `Kset` (the unchanged edges `V_2V_3, ..., V_{N-2}V_{N-1}`).
* `Z_E2_disj` (`k + 3 <= 2m`), `Z_E2_adj` (`k + 2 = 2m`: meet only in `U_2`): heights, `Z_miss_high`, `Z_last`;
* `Z_E4_disj` (`k >= 1`), `Z0_E4_adj` (meet only in `U_1`): `Z_miss_low`, `Z_first`;
* `E2_E4_disj`: `Y = m h` against `Y = 0`;
* `Z_K_disj`, `E2tail_K`, `E4tail_K`: the pieces near the side miss `Kset` (`SmallOK`).
-/

namespace Erdos634.Draft.Wk52

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

theorem hh_pos (H : RedOK B y t m) : 0 < ell B m * Real.sin γ :=
  mul_pos (ell_pos H) (Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H))

/-- the zig-zag edge `k` -/
def ZE (B : PolyA γ δ) (m k : ℕ) : Set Plane := segment ℝ (zg B m k) (zg B m (k + 1))
/-- the tail `[U_2, V_2]` -/
def E2 (B : PolyA γ δ) (m : ℕ) : Set Plane := segment ℝ (zg B m (2 * m - 1)) (B.P.v (1 + 1))
/-- the tail `[V_{N-1}, U_1]` -/
def E4 (B : PolyA γ δ) (m : ℕ) : Set Plane := segment ℝ (B.P.v (0 - 1)) (zg B m 0)

theorem Z_E2_disj (H : RedOK B y t m) {k : ℕ} (hk : k + 3 ≤ 2 * m) : Disjoint (ZE B m k) (E2 B m) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  exact Z_miss_high (uB_norm B) (B.P.v 0) (hh_pos H) H.hm hk (E2_fy H hp2) hp1

theorem Z_E2_adj (H : RedOK B y t m) {k : ℕ} (hk : k + 2 = 2 * m) : ZE B m k ∩ E2 B m = {zg B m (2 * m - 1)} := by
  have hk1 : k = 2 * (m - 1) := by omega
  have hk2 : 2 * m - 1 = 2 * (m - 1) + 1 := by have := H.hm; omega
  apply Set.Subset.antisymm
  · rintro p ⟨hp1, hp2⟩
    have h := Z_last (uB_norm B) (B.P.v 0) (hh_pos H) H.hm (E2_fy H hp2) (by rw [hk1] at hp1; exact hp1)
    rw [hk2]; exact h
  · intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨?_, left_mem_segment ℝ _ _⟩
    show zg B m (2 * m - 1) ∈ segment ℝ (zg B m k) (zg B m (k + 1))
    rw [show k + 1 = 2 * m - 1 by omega]
    exact right_mem_segment ℝ _ _

theorem Z_E4_disj (H : RedOK B y t m) {k : ℕ} (hk : 1 ≤ k) : Disjoint (ZE B m k) (E4 B m) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  exact Z_miss_low (uB_norm B) (B.P.v 0) (hh_pos H) hk (E4_fy H hp2) hp1

theorem Z0_E4_adj (H : RedOK B y t m) : ZE B m 0 ∩ E4 B m = {zg B m 0} := by
  apply Set.Subset.antisymm
  · rintro p ⟨hp1, hp2⟩
    exact Z_first (uB_norm B) (B.P.v 0) (hh_pos H) (E4_fy H hp2) hp1
  · intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩

theorem E2_E4_disj (H : RedOK B y t m) : Disjoint (E2 B m) (E4 B m) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have a := E2_fy H hp1
  have b := E4_fy H hp2
  have := hh_pos H
  have hm : (0 : ℝ) < m := by exact_mod_cast H.hm
  rw [b] at a
  nlinarith

theorem Z_K_disj (H : RedOK B y t m) {M : ℕ} (hS : SmallOK B m M) {k : ℕ} (hk : k + 1 < 2 * m) : Disjoint (ZE B m k) (Kset B M) := by
  rw [Set.disjoint_left]
  intro p hp hK
  exact Nbd_miss_K H hS (Zseg_near H hk hp) hK

theorem E2tail_K (H : RedOK B y t m) {M : ℕ} (hS : SmallOK B m M) : Disjoint (segment ℝ (B.P.v 1) (zg B m (2 * m - 1))) (Kset B M) := by
  rw [Set.disjoint_left]
  intro p hp hK
  exact Nbd_miss_K H hS (V1U2_near H hp) hK

theorem E4tail_K (H : RedOK B y t m) {M : ℕ} (hS : SmallOK B m M) : Disjoint (segment ℝ (B.P.v 0) (zg B m 0)) (Kset B M) := by
  rw [Set.disjoint_left]
  intro p hp hK
  exact Nbd_miss_K H hS (V0U1_near H hp) hK

end

end Erdos634.Draft.Wk52
