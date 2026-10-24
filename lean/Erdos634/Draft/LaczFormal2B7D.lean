import Mathlib
import Erdos634.Draft.LaczFormal2B7C
import Erdos634.Draft.LaczFormalThm21Final
import Erdos634.Draft.LaczFormalCaseIIINote
import Erdos634.Draft.LaczFormalCombi6

/-!
# DCG 48 (2012), Lemma 3.8, part D: the regular case, from Theorem 2.1 (`RG.theorem21_unconditional`)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Thm 2.1, Lemma 3.8), Beeson-Zhang.
`lem38_reg`: a tiling of a rectangle (`PolyTiling N 4`, `v0+v2=v1+v3`, right angle at `v0`) by a non-isosceles right triangle which is regular
for the model relabelled by `σ` (`RegularPQ (relabel T.C σ)`): by Theorem 2.1 one of (i)-(ix) holds; (i) gives the ratio clause, (ii)/(iii) give
rational sides and commensurable sines, (iv)-(vi), (viii), (ix) are excluded by `M = 4` and the angle `π/2`, (vii) forces `α = β = π/4`.
-/

open scoped Classical BigOperators
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
  Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich.L2B7A

namespace Erdos634.Laczkovich.L2B7D

theorem comm_refl' (x : ℝ) : Comm x x := ⟨1, 1, one_pos, one_pos, by simp⟩

theorem comm_symm' {x y : ℝ} (h : Comm x y) : Comm y x := by
  obtain ⟨p, q, hp, hq, e⟩ := h
  exact ⟨q, p, hq, hp, e.symm⟩

theorem pair_of_right : ∀ (σ : Equiv.Perm (Fin 3)) (L S j : Fin 3), L ≠ S → L ≠ j → S ≠ j → σ 2 = j →
    (σ 0 = L ∧ σ 1 = S) ∨ (σ 0 = S ∧ σ 1 = L) := by
  decide

theorem lem38_reg {N : ℕ} (T : PolyTiling N 4) (hpg : T.P.v 0 + T.P.v 2 = T.P.v 1 + T.P.v 3)
    (h0 : T.P.angle 0 = Real.pi / 2) (σ : Equiv.Perm (Fin 3)) (hreg : RegularPQ (relabel T.C σ))
    (L S j : Fin 3) (hLS : L ≠ S) (hLj : L ≠ j) (hSj : S ≠ j) (hj : angleAt T.C.model j = Real.pi / 2)
    (hlt : angleAt T.C.model S < angleAt T.C.model L) :
    LegRat (Real.sin (angleAt T.C.model L) / Real.sin (angleAt T.C.model S)) (T.P.side 3 / T.P.side 0) := by
  have hrect := l2b7_angles T hpg h0
  have hside1 := l2b7_side1 T hpg
  obtain ⟨hu, hw⟩ := l2b7_ne T
  have hs0 : 0 < T.P.side 0 := by rw [← l2b7_side0]; exact norm_pos_iff.mpr hu
  have hs3 : 0 < T.P.side 3 := by rw [← l2b7_side3]; exact norm_pos_iff.mpr hw
  have hρ : 0 < T.P.side 3 / T.P.side 0 := div_pos hs3 hs0
  set A := T.C.model with hA
  have hpair := angle_pair_sum A L S j hLS hLj hSj hj
  have hpL := angleAt_pos' A L
  have hpS := angleAt_pos' A S
  have hrL : 0 < Real.sin (angleAt A L) / Real.sin (angleAt A S) := div_pos (sin_pos' A L) (sin_pos' A S)
  let T' : PolyTiling N 4 := ⟨relabel T.C σ, T.P, by rw [relabel_region]; exact T.region_eq⟩
  have hconcl : Thm21Concl (relabel T.C σ) T.P := theorem21_unconditional N 4 T' hreg
  have hang' : ∀ k, angleAt (relabel T.C σ).model k = angleAt A (σ k) := fun k => relabel_angleAt T.C σ k
  have hinv : ∀ a : Fin 3, angleAt A a = angleAt (relabel T.C σ).model (σ.symm a) := by
    intro a; rw [hang']; simp
  have ratcase : RationalPoly T.P → SinComm (relabel T.C σ) →
      LegRat (Real.sin (angleAt A L) / Real.sin (angleAt A S)) (T.P.side 3 / T.P.side 0) := by
    intro hrat hsc
    obtain ⟨c01, c12, c02⟩ := hsc
    have comm3 : ∀ a b : Fin 3, Comm (Real.sin (angleAt (relabel T.C σ).model a)) (Real.sin (angleAt (relabel T.C σ).model b)) := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        first
        | exact comm_refl' _
        | exact c01
        | exact c12
        | exact c02
        | exact comm_symm' c01
        | exact comm_symm' c12
        | exact comm_symm' c02
    have hc := comm3 (σ.symm L) (σ.symm S)
    rw [← hinv L, ← hinv S] at hc
    obtain ⟨q1, h1⟩ := Erdos634.Laczkovich.Combi4.ratio_of_comm (sin_pos' A L) (sin_pos' A S) hc
    obtain ⟨q2, h2⟩ := Erdos634.Laczkovich.Combi4.ratio_of_comm hs3 hs0 (hrat 3 0)
    have hq2 : q2 ≠ 0 := by
      intro h; rw [h2, h] at hρ; simp at hρ
    exact LegRat.of_rats q1 q2 hq2 h1 h2
  unfold Thm21Concl at hconcl
  rcases hconcl with c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9
  · obtain ⟨⟨-, -⟩, ⟨i, hi⟩, hq⟩ := c1
    have hg : angleAt A (σ 2) = Real.pi / 2 := by rw [← hang', ← hi]; exact hrect i
    have h2 : σ 2 = j := right_unique A _ _ hg hj
    have key : LegRat (Real.sin (angleAt A (σ 0)) / Real.sin (angleAt A (σ 1))) (T.P.side 3 / T.P.side 0) := by
      simp only [hang'] at hq
      set r' := Real.sin (angleAt A (σ 0)) / Real.sin (angleAt A (σ 1)) with hr'def
      rcases hq with ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [hside1] at hq
        have hq0 : (q : ℝ) ≠ 0 := by
          intro h; rw [h, zero_mul] at hq
          have : 0 < T.P.side 0 / T.P.side 3 := div_pos hs0 hs3
          linarith
        refine ⟨q⁻¹, Or.inr ?_⟩
        push_cast
        rw [inv_div, hq, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
      · rw [hside1] at hq
        have hq0 : (q : ℝ) ≠ 0 := by
          intro h; rw [h, zero_mul] at hq
          have : 0 < T.P.side 3 / T.P.side 0 := hρ
          linarith
        refine ⟨q⁻¹, Or.inl ?_⟩
        push_cast
        rw [hq, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
    rcases pair_of_right σ L S j hLS hLj hSj h2 with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · rw [e0, e1] at key; exact key
    · rw [e0, e1] at key
      exact LegRat.of_inv hrL (by rw [inv_div]; exact key)
  · exact ratcase c2.1 c2.2.2
  · exact ratcase c3.1 c3.2.2
  · exfalso; obtain ⟨hM, -⟩ := c4; omega
  · exfalso; obtain ⟨k, hM, hk, -⟩ := c5; omega
  · exfalso; obtain ⟨hM, -⟩ := c6; omega
  · exfalso
    obtain ⟨-, -, hab, ha, hg⟩ := c7
    have e0 : angleAt (relabel T.C σ).model 0 = Real.pi / 4 := by rw [ha]; push_cast; ring
    have e1 : angleAt (relabel T.C σ).model 1 = Real.pi / 4 := by rw [← hab]; exact e0
    have e2 : angleAt (relabel T.C σ).model 2 = Real.pi / 2 := by rw [hg]; push_cast; ring
    have hall : ∀ k, angleAt (relabel T.C σ).model k = Real.pi / 4 ∨ angleAt (relabel T.C σ).model k = Real.pi / 2 := by
      intro k; fin_cases k
      · exact Or.inl e0
      · exact Or.inl e1
      · exact Or.inr e2
    have haL := hall (σ.symm L)
    have haS := hall (σ.symm S)
    rw [← hinv L] at haL
    rw [← hinv S] at haS
    have := Real.pi_pos
    rcases haL with h | h <;> rcases haS with h' | h' <;> linarith
  · exfalso
    obtain ⟨-, -, hang, -⟩ := c8
    have := hang 0
    rw [h0] at this
    rcases this with h | h <;> linarith [Real.pi_pos]
  · exfalso; obtain ⟨hM, -⟩ := c9; omega

end Erdos634.Laczkovich.L2B7D
