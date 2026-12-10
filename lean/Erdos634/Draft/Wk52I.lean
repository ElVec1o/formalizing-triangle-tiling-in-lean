import Erdos634.Draft.Wk52H

/-!
# Wk52I: the strip and the edges of `A'` inside the near zone; smallness with an arbitrary constant (DCG 19 Lemma 7, atom R5s, orientation part I)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
* `isClosed_Nbd`: `Nbd B r` is closed (`r >= 0`), the `r`-thickening of the compact side.
* `Tcar_near`: the closed trapezoid `T_{j+1}` lies in `Nbd B (6 l)` (closure of the open one, `Tin_near`); `trap_edge_near`: its edges lie in `Nbd B (5 l)`.
* `edg_sub`: every edge of `A'` lies in `edgeSetP A ∪ Nbd B (5 l)` (zig-zag in the near zone; `e2`, `e4` split along the side's neighbours; unchanged edges are edges of `A`).
* `exists_small_c`: for every `c > 0` and large `m`, the `c l` neighbourhood of the side misses `Kset` (same compactness proof as `Wk51I.exists_small`, constant `6` replaced by `c`).
-/

namespace Erdos634.Draft.Wk52

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m M : ℕ}

theorem Nbd_eq (B : PolyA γ δ) {r : ℝ} (hr : 0 ≤ r) : Nbd B r = Metric.cthickening r (segment ℝ (B.P.v 0) (B.P.v 1)) := by
  rw [(isCompact_seg (B.P.v 0) (B.P.v 1)).cthickening_eq_biUnion_closedBall hr]
  ext z
  simp [Nbd, Metric.mem_closedBall]

theorem isClosed_Nbd (B : PolyA γ δ) {r : ℝ} (hr : 0 ≤ r) : IsClosed (Nbd B r) := by
  rw [Nbd_eq B hr]; exact Metric.isClosed_cthickening

theorem Tcar_near (H : RedOK B y t m) {j : ℕ} (hj : j < m) : Tcar H j ⊆ Nbd B (6 * ell B m) := by
  have hl : 0 < ell B m := ell_pos H
  intro z hz
  exact ((isClosed_Nbd B (by positivity)).closure_subset_iff.2 (fun w hw => Tin_near H hj hw)) (Tcar_sub_closure_Tin H j hz)

theorem trap_edge_near (H : RedOK B y t m) {j : ℕ} (hj : j < m) {z : Plane} (hz : z ∈ edgeSetP (trapB H j).v) :
    z ∈ Nbd B (5 * ell B m) := by
  have hl : 0 < ell B m := ell_pos H
  have nb : ∀ i : Fin 4, (trapB H j).v i ∈ Nbd B (5 * ell B m) := by
    intro i
    fin_cases i
    · show (trapB H j).v 0 ∈ _
      rw [trapB_v0]; exact side_sub_Nbd (by positivity) (zP_mem_side H hj.le)
    · show (trapB H j).v 1 ∈ _
      rw [trapB_v1]; exact side_sub_Nbd (by positivity) (zP_mem_side H hj)
    · show (trapB H j).v 2 ∈ _
      rw [trapB_v2]; exact zW_near H hj
    · show (trapB H j).v 3 ∈ _
      rw [trapB_v3]; exact zX_near H hj.le
  unfold edgeSetP at hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  exact seg_near (nb i) (nb (i + 1)) hi

theorem seg_in_edgeSet (f : Fin n → Plane) [NeZero n] (i : Fin n) : segment ℝ (f i) (f (i + 1)) ⊆ edgeSetP f :=
  fun _ hp => Set.mem_iUnion.mpr ⟨i, hp⟩

theorem edg_sub (H : RedOK B y t m) (hN : B.N = M + 3) {k : ℕ} (hk : k < nn B m) :
    edg B m k ⊆ edgeSetP B.P.v ∪ Nbd B (5 * ell B m) := by
  have hn := nn_eq (m := m) hN
  have hm := H.hm
  rcases (by omega : k + 1 < 2 * m ∨ k = 2 * m - 1 ∨ (2 * m ≤ k ∧ k + 1 < nn B m) ∨ k = nn B m - 1) with h | h | h | h
  · rw [edg_Z hN h]; exact (Zseg_near H h).trans Set.subset_union_right
  · subst h
    rw [edg_E2 hN hm]
    intro p hp
    rcases E2_sub H hp with h1 | h1
    · exact Or.inl (seg_in_edgeSet B.P.v 1 h1)
    · exact Or.inr (V1U2_near H h1)
  · obtain ⟨x, rfl⟩ : ∃ x, k = 2 * m + x := ⟨k - 2 * m, by omega⟩
    rw [edg_K hN (by omega : x < M)]
    intro p hp
    left
    have : KE B x = segment ℝ (B.P.v ((x + 2 : ℕ) : Fin B.N)) (B.P.v (((x + 2 : ℕ) : Fin B.N) + 1)) := vN_edge B hN (by omega)
    rw [this] at hp
    exact seg_in_edgeSet B.P.v _ hp
  · subst h
    rw [edg_E4 hN hm]
    intro p hp
    rcases E4_sub H hp with h1 | h1
    · left
      have := seg_in_edgeSet B.P.v (0 - 1) 
      rw [sub_add_cancel] at this
      exact this h1
    · exact Or.inr (V0U1_near H h1)

theorem exists_small_c (B : PolyA γ δ) {M : ℕ} (hN : B.N = M + 3) {c : ℝ} (hc : 0 < c) :
    ∃ m1 : ℕ, ∀ m, m1 ≤ m → 1 ≤ m → ∀ z : Plane, (∃ p ∈ segment ℝ (B.P.v 0) (B.P.v 1), dist z p ≤ c * ell B m) → z ∉ Kset B M := by
  have hKo : IsOpen (Kset B M)ᶜ := (isCompact_Kset B M).isClosed.isOpen_compl
  have hsub : segment ℝ (B.P.v 0) (B.P.v 1) ⊆ (Kset B M)ᶜ := fun p hp hK => Set.disjoint_left.1 (side_disj_K B hN) hp hK
  obtain ⟨ε, hε, hth⟩ := (isCompact_seg (B.P.v 0) (B.P.v 1)).exists_thickening_subset_open hKo hsub
  obtain ⟨m1, hm1⟩ := exists_nat_gt (c * ‖eB B‖ / ε)
  refine ⟨m1, fun m hm hm1' => ?_⟩
  intro z ⟨p, hp, hd⟩ hzK
  have hmR : (m1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1'
  have h6 : c * ell B m < ε := by
    unfold ell
    have : c * ‖eB B‖ / ε < m := lt_of_lt_of_le hm1 hmR
    rw [div_lt_iff₀ hε] at this
    rw [← mul_div_assoc, div_lt_iff₀ hm0]
    linarith
  have hz : z ∈ Metric.thickening ε (segment ℝ (B.P.v 0) (B.P.v 1)) :=
    Metric.mem_thickening_iff.mpr ⟨p, hp, lt_of_le_of_lt hd h6⟩
  exact hth hz hzK

end

end Erdos634.Draft.Wk52
