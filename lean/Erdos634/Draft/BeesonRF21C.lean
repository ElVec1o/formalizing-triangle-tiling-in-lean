import Mathlib
import Erdos634.Draft.BeesonZ61B
import Erdos634.Draft.BeesonRF21B

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemmas 3.1/3.4 on a real `CongruentDissection`: parity of the c-count and the corner counts

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Sect. 3, Lemma 3.1 proof, Lemma 3.4 proof), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `c_count_even`: at every vertex `p` as in `BeesonZ61B.vertex_type` (tile angles `(alpha, beta, 2 pi/3)`, `alpha` irrational, angle sum `pi` or `2 pi`) the number of
  tiles with a c edge ending at `p` (the alpha- and beta-corners) is EVEN.  This is the count that feeds the fan parity step `BeesonRF21A.lemma31` (simple: 2, star: 6).
* `corner_counts_real`: Lemma 3.4, first paragraph: for the target corners, `x_c, y_c, z_c` = numbers of alpha-, beta-, gamma-corners at corner `c`; either one tile
  per corner with one of each kind (the target is similar to the tile), or no gamma corner, three alpha, three beta.  This replaces the hypothesis `hgamma0` of
  `BeesonZ61C.balance_real` by a proof (the printed "the other two angles are alpha and beta" is the total count, not a corner-wise statement).
* `corner_types_real`: Lemma 3.4, last paragraph: if every corner of the target meets at least two alpha/beta tiles (consequence of "the boundary is a union of c
  edges"), the target angles are `(pi/3, pi/3, pi/3)` or `(2 alpha, 2 beta, pi/3)` in some order.
NOT here: the passage from "every boundary tile is supported by its c edge" to the corner hypothesis of `corner_types_real` (segment layer), and the c-link digraph
(`BeesonRF21B` carries the degree step conditionally).  The witness `BeesonRF21D.witness_143` instantiates `corner_counts_real` on the kernel-checked 143-tiling of
`(39,49,55)` by `(3,5,7)`; the 143-tiling is on the rational branch of Lemma 3.4 (a c-relation exists, `7 j = 3 p + 5 q`), so the hypothesis of `corner_types_real`
is NOT satisfied by any real tiling in the corpus; its satisfiability is shown on the numbers only (`BeesonRF21D.corner_types_numbers`).  Which real tilings have a
2 pi/3 tile: the corpus has the 143-tiling; no tiling of the equilateral triangle (e.g. N = 1215) is in Lean.
-/

namespace Erdos634.Draft.BeesonRF21

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonZ22 Erdos634.Draft.BeesonZ61

variable {N : ℕ}

/-- **c-count parity at a vertex of a real dissection.** -/
theorem c_count_even (D : CongruentDissection N) (ρ : Equiv.Perm (Fin 3))
    (hγ : mA D (ρ 2) = 2 * Real.pi / 3) (hirr : ∀ r : ℚ, mA D (ρ 0) ≠ (r : ℝ) * Real.pi)
    (p : Plane) (s : ℕ) (hs : s = 1 ∨ s = 2) (hsum : ∑ i, (D.tile i).localAngle p = s * Real.pi)
    (hv : ∃ i j, (D.tile i).pts j = p) : Even (nk D p (ρ 0) + nk D p (ρ 1)) := by
  obtain ⟨t, h0, h1, _⟩ := vertex_type D ρ hγ hirr p s hs hsum hv
  rw [h0, h1]
  exact ⟨t.a, by simp [VT.b]⟩

/-- Lemma 3.4, first paragraph, on a real dissection. -/
theorem corner_counts_real (D : CongruentDissection N) (ρ : Equiv.Perm (Fin 3))
    (hγ : mA D (ρ 2) = 2 * Real.pi / 3) (hirr : ∀ r : ℚ, mA D (ρ 0) ≠ (r : ℝ) * Real.pi) :
    ((∑ c, nk D (D.target.pts c) (ρ 2)) = 1 ∧ (∑ c, nk D (D.target.pts c) (ρ 0)) = 1 ∧ (∑ c, nk D (D.target.pts c) (ρ 1)) = 1 ∧
      ∀ c, nk D (D.target.pts c) (ρ 0) + nk D (D.target.pts c) (ρ 1) + nk D (D.target.pts c) (ρ 2) = 1) ∨
    ((∑ c, nk D (D.target.pts c) (ρ 2)) = 0 ∧ (∑ c, nk D (D.target.pts c) (ρ 0)) = 3 ∧ (∑ c, nk D (D.target.pts c) (ρ 1)) = 3) := by
  have hre : ∀ c, ∑ k : Fin 3, (nk D (D.target.pts c) k : ℝ) * mA D k =
      (nk D (D.target.pts c) (ρ 0) : ℝ) * mA D (ρ 0) + (nk D (D.target.pts c) (ρ 1) : ℝ) * mA D (ρ 1) +
        (nk D (D.target.pts c) (ρ 2) : ℝ) * mA D (ρ 2) := fun c =>
    (Equiv.sum_comp ρ (fun k => (nk D (D.target.pts c) k : ℝ) * mA D k)).symm.trans (Fin.sum_univ_three _)
  have hsum3 : mA D (ρ 0) + mA D (ρ 1) + mA D (ρ 2) = Real.pi := by
    have := (Equiv.sum_comp ρ (fun k => mA D k)).symm
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [Erdos634.Draft.BeesonZ61.mA_sum D, Fin.sum_univ_three (fun k => mA D k)]
  refine corner_counts (mA D (ρ 0)) (mA D (ρ 1)) (mA D (ρ 2)) hγ (by linarith) hirr
    (fun c => nk D (D.target.pts c) (ρ 0)) (fun c => nk D (D.target.pts c) (ρ 1)) (fun c => nk D (D.target.pts c) (ρ 2)) ?_ ?_
  · have h := fun c => (corner_sum D c).trans (rfl : tA D c = tA D c)
    have h2 : ∑ c, ((nk D (D.target.pts c) (ρ 0) : ℝ) * mA D (ρ 0) + (nk D (D.target.pts c) (ρ 1) : ℝ) * mA D (ρ 1) +
        (nk D (D.target.pts c) (ρ 2) : ℝ) * mA D (ρ 2)) = ∑ c, tA D c :=
      Finset.sum_congr rfl (fun c _ => by rw [← hre c]; exact h c)
    beta_reduce
    rw [h2, Fin.sum_univ_three]; exact tA_sum D
  · intro c
    beta_reduce
    by_contra hlt
    have h0 : nk D (D.target.pts c) (ρ 0) = 0 := by omega
    have h1 : nk D (D.target.pts c) (ρ 1) = 0 := by omega
    have h2 : nk D (D.target.pts c) (ρ 2) = 0 := by omega
    have := corner_sum D c
    rw [hre c, h0, h1, h2] at this
    simp at this
    exact (tA_pos D c).ne' this.symm

/-- Lemma 3.4, last paragraph, on a real dissection: at least two alpha/beta tiles at each corner. -/
theorem corner_types_real (D : CongruentDissection N) (ρ : Equiv.Perm (Fin 3))
    (hγ : mA D (ρ 2) = 2 * Real.pi / 3) (hirr : ∀ r : ℚ, mA D (ρ 0) ≠ (r : ℝ) * Real.pi)
    (h2 : ∀ c, 2 ≤ nk D (D.target.pts c) (ρ 0) + nk D (D.target.pts c) (ρ 1)) :
    (∀ c, tA D c = Real.pi / 3) ∨ ∃ c d e : Fin 3, c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      tA D c = 2 * mA D (ρ 0) ∧ tA D d = 2 * mA D (ρ 1) ∧ tA D e = Real.pi / 3 := by
  have hre : ∀ c, ∑ k : Fin 3, (nk D (D.target.pts c) k : ℝ) * mA D k =
      (nk D (D.target.pts c) (ρ 0) : ℝ) * mA D (ρ 0) + (nk D (D.target.pts c) (ρ 1) : ℝ) * mA D (ρ 1) +
        (nk D (D.target.pts c) (ρ 2) : ℝ) * mA D (ρ 2) := fun c =>
    (Equiv.sum_comp ρ (fun k => (nk D (D.target.pts c) k : ℝ) * mA D k)).symm.trans (Fin.sum_univ_three _)
  have hsum3 : mA D (ρ 0) + mA D (ρ 1) + mA D (ρ 2) = Real.pi := by
    have := (Equiv.sum_comp ρ (fun k => mA D k)).symm
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [Erdos634.Draft.BeesonZ61.mA_sum D, Fin.sum_univ_three (fun k => mA D k)]
  have hcc := corner_counts_real D ρ hγ hirr
  have hz : ∀ c, nk D (D.target.pts c) (ρ 2) = 0 := by
    rcases hcc with ⟨-, -, -, h⟩ | ⟨hz, -, -⟩
    · intro c; have := h c; have := h2 c; omega
    · intro c
      have := (Finset.sum_eq_zero_iff.mp hz) c (Finset.mem_univ _)
      exact this
  have hx : ∑ c, nk D (D.target.pts c) (ρ 0) = 3 ∧ ∑ c, nk D (D.target.pts c) (ρ 1) = 3 := by
    rcases hcc with ⟨-, -, -, h⟩ | ⟨-, hx, hy⟩
    · exfalso
      have a0 := h 0; have a1 := h 1; have a2 := h 2
      have := h2 0; have := h2 1; have := h2 2
      omega
    · exact ⟨hx, hy⟩
  have hβ : mA D (ρ 1) = Real.pi / 3 - mA D (ρ 0) := by rw [hγ] at hsum3; linarith
  have hang : ∀ c, tA D c = (nk D (D.target.pts c) (ρ 0) : ℝ) * mA D (ρ 0) + (nk D (D.target.pts c) (ρ 1) : ℝ) * mA D (ρ 1) := by
    intro c
    rw [← corner_sum D c, hre c, hz c]; simp
  rcases corner_final _ _ hx.1 hx.2 h2 with h | ⟨c, d, e, hcd, hce, hde, a1, a2, a3, a4, a5, a6⟩
  · left
    intro c
    rw [hang c, (h c).1, (h c).2, hβ]; push_cast; ring
  · right
    refine ⟨c, d, e, hcd, hce, hde, ?_, ?_, ?_⟩
    · rw [hang c, a1, a2]; push_cast; ring
    · rw [hang d, a3, a4]; push_cast; ring
    · rw [hang e, a5, a6, hβ]; push_cast; ring

#print axioms c_count_even
#print axioms corner_counts_real
#print axioms corner_types_real

end Erdos634.Draft.BeesonRF21
