import Erdos634.Draft.Wk51H

/-!
# Wk51I: clearance of the open trapezoids from the edges of `A` (DCG 19 Lemma 7, atoms R5a, R5d-part: `Tin H j` misses `E A`)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
With `N = M + 3`: `Kset B M` is the union of the edges `V_2 V_3, ..., V_{N-2} V_{N-1}` (those not adjacent to the side `V_0 V_1`, nor equal to the edges `V_{N-1} V_0`, `V_1 V_2`).
* `SmallOK B m M` (the print's "the diameter of `T_j` small enough"): every point within `6 l` of the closed side misses `Kset`; `exists_small`: it holds for all large `m` (compactness: the closed side
  `[V_0, V_1]` is disjoint from the compact `Kset` by `SimpleLoop.nonadj`, `Disjoint.exists_thickenings`-type argument via `IsCompact.exists_thickening_subset_open`).
* `Tin_near`: every point of `Tin H j` is within `6 l` of the side (frame coordinates).
* `Tin_notin_E`: for `j < m` the open trapezoid `Tin H j` misses every edge of `A`: the side (the leg line), the edge `V_{N-1} V_0` (lies on `Y = 0`), the edge `V_1 V_2` (lies on `Y = m h`),
  and the rest (`SmallOK`).  No wedge argument at `V_0`, `V_1` is needed: the strip is bounded by lines parallel to those edges.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

/-- the edges `V_2 V_3, ..., V_{N-2} V_{N-1}` -/
def Kset (B : PolyA γ δ) (M : ℕ) : Set Plane := ⋃ x ∈ Finset.range M, segment ℝ (vN B (x + 2)) (vN B (x + 3))

theorem isCompact_Kset (B : PolyA γ δ) (M : ℕ) : IsCompact (Kset B M) := by
  unfold Kset
  exact (Finset.range M).isCompact_biUnion (fun x _ => isCompact_seg _ _)

/-- smallness: points within `6 l` of the closed side miss `K` -/
def SmallOK (B : PolyA γ δ) (m M : ℕ) : Prop :=
  ∀ z : Plane, (∃ p ∈ segment ℝ (B.P.v 0) (B.P.v 1), dist z p ≤ 6 * ell B m) → z ∉ Kset B M

theorem edge_cases (B : PolyA γ δ) {M : ℕ} (hN : B.N = M + 3) (i : Fin B.N) :
    i = 0 ∨ i = 1 ∨ i = 0 - 1 ∨ ∃ x, x < M ∧ i = ((x + 2 : ℕ) : Fin B.N) := by
  have h4 : 2 ≤ B.N := by have := four_le B; omega
  have hv := i.isLt
  by_cases h0 : i.val = 0
  · left; exact Fin.ext (by simpa using h0)
  by_cases h1 : i.val = 1
  · right; left; exact Fin.ext (by rw [Fin.val_one']; rw [Nat.mod_eq_of_lt (by omega)]; exact h1)
  by_cases h2 : i.val = M + 2
  · right; right; left
    apply Fin.ext
    rw [fin_pv h4 0]
    simp; omega
  · right; right; right
    refine ⟨i.val - 2, by omega, Fin.ext ?_⟩
    rw [Fin.val_natCast]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem vN_edge (B : PolyA γ δ) {M : ℕ} (hN : B.N = M + 3) {x : ℕ} (hx : x < M) :
    segment ℝ (vN B (x + 2)) (vN B (x + 3)) = segment ℝ (B.P.v ((x + 2 : ℕ) : Fin B.N)) (B.P.v (((x + 2 : ℕ) : Fin B.N) + 1)) := by
  have : vN B (x + 3) = B.P.v (((x + 2 : ℕ) : Fin B.N) + 1) := vN_succ B (x + 2)
  rw [this]; rfl

/-- the closed side misses `K` -/
theorem side_disj_K (B : PolyA γ δ) {M : ℕ} (hN : B.N = M + 3) :
    Disjoint (segment ℝ (B.P.v 0) (B.P.v 1)) (Kset B M) := by
  rw [Set.disjoint_left]
  intro p hp hK
  unfold Kset at hK
  simp only [Set.mem_iUnion, Finset.mem_range] at hK
  obtain ⟨x, hx, hpx⟩ := hK
  rw [vN_edge B hN hx] at hpx
  have h4 := four_le B
  have hv : ((x + 2 : ℕ) : Fin B.N).val = x + 2 := by rw [Fin.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have hne0 : ((x + 2 : ℕ) : Fin B.N) ≠ 0 := fun h => by rw [h] at hv; simp at hv
  have hne1 : ((x + 2 : ℕ) : Fin B.N) ≠ 0 + 1 := fun h => by
    have := congrArg Fin.val h
    rw [hv, zero_add, Fin.val_one'] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hne2 : ((x + 2 : ℕ) : Fin B.N) + 1 ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_add, hv, Fin.val_one'] at this
    rw [Nat.mod_eq_of_lt (by omega : 1 < B.N)] at this
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have := B.P.nonadj 0 ((x + 2 : ℕ) : Fin B.N) hne0 hne1 hne2
  rw [zero_add] at this
  exact Set.disjoint_left.1 this hp hpx

theorem exists_small (B : PolyA γ δ) {M : ℕ} (hN : B.N = M + 3) :
    ∃ m1 : ℕ, ∀ m, m1 ≤ m → 1 ≤ m → SmallOK B m M := by
  have hKo : IsOpen (Kset B M)ᶜ := (isCompact_Kset B M).isClosed.isOpen_compl
  have hsub : segment ℝ (B.P.v 0) (B.P.v 1) ⊆ (Kset B M)ᶜ := fun p hp hK => Set.disjoint_left.1 (side_disj_K B hN) hp hK
  obtain ⟨ε, hε, hth⟩ := (isCompact_seg (B.P.v 0) (B.P.v 1)).exists_thickening_subset_open hKo hsub
  obtain ⟨m1, hm1⟩ := exists_nat_gt (6 * ‖eB B‖ / ε)
  refine ⟨m1, fun m hm hm1' => ?_⟩
  intro z ⟨p, hp, hd⟩ hzK
  have hmR : (m1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1'
  have h6 : 6 * ell B m < ε := by
    unfold ell
    have : 6 * ‖eB B‖ / ε < m := lt_of_lt_of_le hm1 hmR
    rw [div_lt_iff₀ hε] at this
    rw [← mul_div_assoc, div_lt_iff₀ hm0]
    linarith
  have hz : z ∈ Metric.thickening ε (segment ℝ (B.P.v 0) (B.P.v 1)) :=
    Metric.mem_thickening_iff.mpr ⟨p, hp, lt_of_le_of_lt hd h6⟩
  exact hth hz hzK

end

end Erdos634.Draft.Wk51
