import Mathlib
import Erdos634.Draft.LaczFormalThm33iii3
import Erdos634.Draft.LaczFormalL6Rat
import Erdos634.Draft.BeesonMap36f

/-!
# Wk32: an equilateral target tiled by a right tile satisfies the conclusion of Beeson's Theorem 7.8 (closes named gap W32-G2)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9, Theorem 7.8, Lemma 7.7), Beeson-Rosu, Laczkovich (DCG 48 (2012) Thm 3.3), Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

The printed Theorem 7.8 says "isosceles triangle ABC"; its proof (Lemma 7.7) treats the non-equilateral case.  For an EQUILATERAL ABC the printed conclusion
still holds, by the existing Lean `RG.thm33_only_if` (Laczkovich Theorem 3.3, only if) and `equilateral_tile_iii` (`N = 2 n^2` or `6 n^2`):
`equi_right_conc : Equilateral D, tile (alpha, beta, pi/2)  =>  Thm78Conc N` (cases (ii) `N` twice a square, (iii) `N = 6 k^2`).
-/

open scoped Classical

namespace Erdos634.Wk32

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.BeesonMap36 Erdos634.BeesonMap34

theorem tileAngles_swap23 {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TileAngles D x y z) : TileAngles D x z y := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  refine ⟨(Equiv.swap (1 : Fin 3) 2).trans σ, ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply]; rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]; exact h0
  · simp only [Equiv.trans_apply]; rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]; exact h2
  · simp only [Equiv.trans_apply]; rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]; exact h1

theorem tileAngles_rot {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TileAngles D x y z) : TileAngles D y z x := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  refine ⟨cyc.trans σ, ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply]; rw [cyc_vals.1]; exact h1
  · simp only [Equiv.trans_apply]; rw [cyc_vals.2.1]; exact h2
  · simp only [Equiv.trans_apply]; rw [cyc_vals.2.2]; exact h0

/-- a tile with a right angle on an equilateral target has angles `(pi/6, pi/3, pi/2)` (as a labelled triple, after relabelling). -/
theorem equi_right_angles {N : ℕ} (D : CongruentDissection N) (hE : Equilateral D) {α β : ℝ}
    (ht : TileAngles D α β (Real.pi / 2)) : TileAngles D (Real.pi / 6) (Real.pi / 3) (Real.pi / 2) := by
  have hpi := Real.pi_pos
  obtain ⟨x, y, z, hxyz, hc⟩ := Erdos634.Draft.LaczFormal.RG.thm33_only_if D hE
  have hsum := tile_sum hxyz
  obtain ⟨hx0, hy0, hz0⟩ := tile_pos hxyz
  -- a model angle equals pi/2, hence one of x, y, z
  have hr : x = Real.pi / 2 ∨ y = Real.pi / 2 ∨ z = Real.pi / 2 := by
    obtain ⟨σ, -, -, h2⟩ := ht
    obtain ⟨τ, g0, g1, g2⟩ := hxyz
    obtain ⟨j, hj⟩ := τ.surjective (σ 2)
    have e : D.model.angleAt (τ j) = Real.pi / 2 := by rw [hj]; exact h2
    fin_cases j
    · left; exact g0.symm.trans e
    · right; left; exact g1.symm.trans e
    · right; right; exact g2.symm.trans e
  rcases hc with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hz, -, -, -⟩
  · exfalso
    rcases hr with h | h | h <;> linarith
  · -- (pi/6, pi/2, pi/3)
    rw [hx, hy, hz] at hxyz
    exact tileAngles_swap23 hxyz
  · rcases hz with hz | hz
    · rcases hr with h | h | h
      · have hy' : y = Real.pi / 6 := by linarith
        rw [h, hy', hz] at hxyz
        exact tileAngles_rot hxyz
      · have hx' : x = Real.pi / 6 := by linarith
        rw [h, hx', hz] at hxyz
        exact tileAngles_swap23 hxyz
      · linarith
    · exfalso
      rcases hr with h | h | h <;> linarith

theorem equi_right_conc {N : ℕ} (D : CongruentDissection N) (hE : Equilateral D) {α β : ℝ}
    (ht : TileAngles D α β (Real.pi / 2)) : Erdos634.BeesonMap24c.Thm78Conc N := by
  rcases equilateral_tile_iii D hE (equi_right_angles D hE ht) with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact Or.inr (Or.inl ⟨n, hn⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n, hn⟩))

end Erdos634.Wk32

#print axioms Erdos634.Wk32.equi_right_angles
#print axioms Erdos634.Wk32.equi_right_conc
