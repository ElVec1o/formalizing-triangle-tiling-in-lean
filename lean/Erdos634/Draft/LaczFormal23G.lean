import Mathlib
import Erdos634.Draft.LaczFormal23F
import Erdos634.Draft.LaczFormal23C

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part G: Lemma 22 for a rectangle (labelled dissections)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 21 and Lemma 22, pp.294-296), Beeson-Zhang.

`lemma22_labelled`: let `R` be a `RegionDissection` of `Rect W H` all of whose tiles carry the three angles `a 0, a 1, a 2`
(`angleAt (tile i) k = a (lab i k)`, `lab i` a permutation), with `a l > 0`, `sum a = pi`, no `a l = pi/2`.  Then every `a l / pi` is
rational.  (Lemma 22: a triangle tiling a rectangle is right-angled or has angles in `Q pi`.)  The geometric input is the vertex
data of part F (`vertex_sum_mem`, `origin_vertex`, `total_cnt`), the arithmetic is part C (`rational_of_vertex_eqs`).
-/

open Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement

namespace Erdos634.Laczkovich.L23G

open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L23F

theorem lemma22_labelled {N : ℕ} (R : RegionDissection N) (lab : Fin N → Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ)
    {W H : ℝ} (hW : 0 < W) (hH : 0 < H) (hreg : R.region = Rect W H)
    (hlab : ∀ i k, angleAt (R.tile i) k = a (lab i k))
    (hpos : ∀ l, 0 < a l) (hsum : ∑ l, a l = Real.pi) (hnr : ∀ l, a l ≠ Real.pi / 2) :
    ∀ l, ∃ q : ℚ, a l = q * Real.pi := by
  have hpi := Real.pi_pos
  set ρ : Equiv.Perm (Fin 3) := Tuple.sort a with hρ
  have hmono : Monotone (a ∘ ρ) := Tuple.monotone_sort a
  have h01 : a (ρ 0) ≤ a (ρ 1) := hmono (by decide)
  have h12 : a (ρ 1) ≤ a (ρ 2) := hmono (by decide)
  have hsum' : a (ρ 0) + a (ρ 1) + a (ρ 2) = Real.pi := by
    have := Equiv.sum_comp ρ a
    rw [Fin.sum_univ_three] at this
    rw [← hsum, ← this]
  have hS : ∀ V ∈ vtx R, ∑ l, (cnt R lab V l : ℝ) * a l = (cnt R lab V (ρ 0) : ℝ) * a (ρ 0) +
      (cnt R lab V (ρ 1) : ℝ) * a (ρ 1) + (cnt R lab V (ρ 2) : ℝ) * a (ρ 2) := by
    intro V _
    have := Equiv.sum_comp ρ (fun l => (cnt R lab V l : ℝ) * a l)
    rw [Fin.sum_univ_three] at this
    rw [← this]
  have hmain := Erdos634.Laczkovich.L23C.rational_of_vertex_eqs (ι := ↥(vtx R))
    (a (ρ 0)) (a (ρ 1)) (a (ρ 2)) (hpos _) h01 h12 hsum' (hnr _)
    (fun V => cnt R lab V.1 (ρ 0)) (fun V => cnt R lab V.1 (ρ 1)) (fun V => cnt R lab V.1 (ρ 2))
    (fun V => (∑ l, (cnt R lab V.1 l : ℝ) * a l) / Real.pi)
    ?_ ?_ ?_ ?_ ?_
  · obtain ⟨x, y, hx, hy⟩ := hmain
    intro l
    obtain ⟨j, rfl⟩ := ρ.surjective l
    fin_cases j
    · exact ⟨x, hx⟩
    · exact ⟨y, hy⟩
    · refine ⟨1 - x - y, ?_⟩
      push_cast
      show a (ρ 2) = _
      have : a (ρ 2) = Real.pi - a (ρ 0) - a (ρ 1) := by linarith
      rw [this, hx, hy]; ring
  · intro V
    rcases vertex_sum_mem hW hH hreg hlab V.2 with h | h | h
    · left; beta_reduce; rw [h]; field_simp
    · right; left; beta_reduce; rw [h]; field_simp
    · right; right; beta_reduce; rw [h]; field_simp
  · intro V
    beta_reduce
    rw [← hS V.1 V.2]
    field_simp
  · rw [Finset.sum_coe_sort (vtx R) (fun V => cnt R lab V (ρ 0)),
      Finset.sum_coe_sort (vtx R) (fun V => cnt R lab V (ρ 2)), total_cnt, total_cnt]
  · rw [Finset.sum_coe_sort (vtx R) (fun V => cnt R lab V (ρ 1)),
      Finset.sum_coe_sort (vtx R) (fun V => cnt R lab V (ρ 2)), total_cnt, total_cnt]
  · obtain ⟨h0, hs0⟩ := origin_vertex hW hH hreg hlab
    refine ⟨⟨0, h0⟩, ?_⟩
    show (∑ l, (cnt R lab 0 l : ℝ) * a l) / Real.pi = 1 / 2
    rw [hs0]; field_simp

end Erdos634.Laczkovich.L23G
