import Erdos634.Draft.LaczFormalThm21Final
import Erdos634.Draft.LaczFormal9z2

/-!
# Laczkovich DCG 48 (2012), Theorem 2.1: literal-form corollary (row V01) and branch-level witness table

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012), Thm 2.1), Beeson, Rosu, Zhang.  Formalization debt, not /goal progress.

Print, case (v): `N = 2k >= 8`, each angle `alpha + beta`, sides `a_1..a_k, a_1..a_k` "in this order", `a_1..a_{k-1}` geometric of quotient
`q = sin alpha / sin beta`, `a_k >= q^{k-1} a_1`.  The library `Concl5` leaves the start vertex `s`, the direction `rev` and the orientation of `q`
existential.  Here: `Concl5Lit C P x y rev` has `q = sin x / sin y` with the angles `x y` EXPLICIT parameters, the start vertex FIXED to `v 0`, and
only the direction a parameter.  `theorem21_literal`: whenever `RegularPQ`, (i)-(iv),(vi)-(ix) as in the library, or (v) in this form for a
rotated copy `P'` of the polygon (same carrier, same vertex set, same tiling `C`) and some `(x, y) = (angle0, angle1)` or `(angle1, angle0)`.
Print note (internal working notes): the print writes `q^(k-1)` in the theorem and `q^k` in its proof; the theorem line is followed (V01c).
Hypotheses witnessed: `RegularPQ` by every row of `thm21_branch_table` (instances from LaczFormal9z2).
-/

open Erdos634.Draft.LaczFormal.Thm21 Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.AreaDet

namespace Erdos634.Draft.LaczFormal.REG6

/-- Rotation of a strictly convex polygon by `s` vertices. -/
noncomputable def rotPoly {M : ℕ} [NeZero M] (P : ConvPoly M) (s : Fin M) : ConvPoly M where
  v i := P.v (i + s)
  three_le := P.three_le
  left i j hj hj1 := by
    have h := P.left (i + s) (j + s) (fun h => hj (add_right_cancel h))
      (fun h => hj1 (add_right_cancel (by rw [h]; abel)))
    have e : i + 1 + s = i + s + 1 := by abel
    simpa only [e] using h

theorem rot_side {M : ℕ} [NeZero M] (P : ConvPoly M) (s i : Fin M) : (rotPoly P s).side i = P.side (i + s) := by
  unfold ConvPoly.side rotPoly
  have e : i + 1 + s = i + s + 1 := by abel
  simp only [e]

theorem rot_angle {M : ℕ} [NeZero M] (P : ConvPoly M) (s i : Fin M) : (rotPoly P s).angle i = P.angle (i + s) := by
  unfold ConvPoly.angle rotPoly
  have e1 : i - 1 + s = i + s - 1 := by abel
  have e2 : i + 1 + s = i + s + 1 := by abel
  simp only [e1, e2]

theorem rot_carrier {M : ℕ} [NeZero M] (P : ConvPoly M) (s : Fin M) : (rotPoly P s).carrier = P.carrier := by
  ext x
  unfold ConvPoly.carrier rotPoly
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h j
    have := h (j - s)
    have e : j - s + s = j := by abel
    have e' : j - s + 1 + s = j + 1 := by abel
    simpa only [e, e'] using this
  · intro h i
    have := h (i + s)
    have e' : i + 1 + s = i + s + 1 := by abel
    simpa only [e'] using this

/-- (v) with fixed start vertex `v 0`, explicit angles `x, y`, `q = sin x / sin y`. -/
def Concl5Lit {N M : ℕ} [NeZero M] (C : CongruentRegionDissection N) (P : ConvPoly M) (x y : ℝ) (rev : Bool) : Prop :=
  ∃ k : ℕ, M = 2 * k ∧ 4 ≤ k ∧ RationalPoly P ∧ (∀ i, P.angle i = angleAt C.model 0 + angleAt C.model 1) ∧
    (∀ i : Fin M, P.side i = P.side (i + Fin.ofNat M k)) ∧
    ∃ a : ℕ → ℝ, (∀ n, a n = if rev then P.side (0 - (Fin.ofNat M n) - 1) else P.side (0 + (Fin.ofNat M n))) ∧
      (∀ n, n + 2 < k → a (n + 1) = Real.sin x / Real.sin y * a n) ∧ (Real.sin x / Real.sin y) ^ (k - 1) * a 0 ≤ a (k - 1)

/-- Library `Concl5` is equivalent to the literal form on a rotated copy. -/
theorem concl5_to_lit {N M : ℕ} [NeZero M] (C : CongruentRegionDissection N) (P : ConvPoly M) (h : Concl5 C P) :
    ∃ (P' : ConvPoly M) (x y : ℝ) (rev : Bool),
      P'.carrier = P.carrier ∧ (∀ i, ∃ j, P'.v i = P.v j) ∧
      ((x = angleAt C.model 0 ∧ y = angleAt C.model 1) ∨ (x = angleAt C.model 1 ∧ y = angleAt C.model 0)) ∧ Concl5Lit C P' x y rev := by
  obtain ⟨k, hM, hk, hrat, hang, hsym, q, hq, s, rev, a, ha, hgeo, hlast⟩ := h
  refine ⟨rotPoly P s, ?_⟩
  have key : ∀ x y : ℝ, q = Real.sin x / Real.sin y →
      ((x = angleAt C.model 0 ∧ y = angleAt C.model 1) ∨ (x = angleAt C.model 1 ∧ y = angleAt C.model 0)) →
      ∃ (x y : ℝ) (rev : Bool), (rotPoly P s).carrier = P.carrier ∧ (∀ i, ∃ j, (rotPoly P s).v i = P.v j) ∧
      ((x = angleAt C.model 0 ∧ y = angleAt C.model 1) ∨ (x = angleAt C.model 1 ∧ y = angleAt C.model 0)) ∧
      Concl5Lit C (rotPoly P s) x y rev := by
    intro x y hxy hor
    refine ⟨x, y, rev, rot_carrier P s, fun i => ⟨i + s, rfl⟩, hor, k, hM, hk, ?_, ?_, ?_, a, ?_, ?_, ?_⟩
    · intro i j
      rw [rot_side, rot_side]; exact hrat _ _
    · intro i; rw [rot_angle]; exact hang _
    · intro i
      rw [rot_side, rot_side]
      have e : i + Fin.ofNat M k + s = i + s + Fin.ofNat M k := by abel
      rw [e]; exact hsym _
    · intro n
      rw [ha n]
      cases rev
      · simp only [rot_side, Bool.false_eq_true, ↓reduceIte]
        congr 1; abel
      · simp only [rot_side, ↓reduceIte]
        congr 1; abel
    · intro n hn; rw [← hxy]; exact hgeo n hn
    · rw [← hxy]; exact hlast
  rcases hq with hq | hq
  · obtain ⟨x, y, rev', h⟩ := key _ _ hq (Or.inl ⟨rfl, rfl⟩)
    exact ⟨x, y, rev', h⟩
  · obtain ⟨x, y, rev', h⟩ := key _ _ hq (Or.inr ⟨rfl, rfl⟩)
    exact ⟨x, y, rev', h⟩

/-- **Theorem 2.1, literal form** (case (v): fixed start vertex, `q = sin alpha / sin beta` with explicit `(alpha, beta)`). -/
theorem theorem21_literal (N M : ℕ) [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C) :
    Concl1 T.C T.P ∨ Concl2 T.C T.P ∨ Concl3 T.C T.P ∨ Concl4 T.C T.P ∨
    (∃ (P' : ConvPoly M) (x y : ℝ) (rev : Bool), P'.carrier = T.P.carrier ∧ (∀ i, ∃ j, P'.v i = T.P.v j) ∧
      ((x = angleAt T.C.model 0 ∧ y = angleAt T.C.model 1) ∨ (x = angleAt T.C.model 1 ∧ y = angleAt T.C.model 0)) ∧
      Concl5Lit T.C P' x y rev) ∨
    Concl6 T.C T.P ∨ Concl7 T.C T.P ∨ Concl8 T.C T.P ∨ Concl9 T.C T.P := by
  rcases Erdos634.Draft.LaczFormal.RG.theorem21_unconditional N M T hreg with h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (concl5_to_lit _ _ h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- Branch-level witness table: for each branch (i)-(ix) a regular tiling attaining it, with the literal statement's branch (v) for the
204-tile octagon. -/
theorem thm21_branch_table :
    (∃ T : PolyTiling 2 4, RegularPQ T.C ∧ Concl1 T.C T.P) ∧
    (∃ T : PolyTiling 2 4, RegularPQ T.C ∧ Concl2 T.C T.P) ∧
    (∃ T : PolyTiling 2 4, RegularPQ T.C ∧ Concl3 T.C T.P) ∧
    (∃ T : PolyTiling 9 3, RegularPQ T.C ∧ Concl4 T.C T.P) ∧
    (∃ T : PolyTiling 204 8, RegularPQ T.C ∧ ∃ (P' : ConvPoly 8) (x y : ℝ) (rev : Bool),
       P'.carrier = T.P.carrier ∧ ((x = angleAt T.C.model 0 ∧ y = angleAt T.C.model 1) ∨ (x = angleAt T.C.model 1 ∧ y = angleAt T.C.model 0)) ∧
       Concl5Lit T.C P' x y rev) ∧
    (∃ T : PolyTiling (2 + 2 + 2 + 2 + 2) 6, RegularPQ T.C ∧ Concl6 T.C T.P) ∧
    (∃ T : PolyTiling 8 8, RegularPQ T.C ∧ Concl7 T.C T.P) ∧
    (∃ T : PolyTiling 2 4, RegularPQ T.C ∧ Concl8 T.C T.P) ∧
    (∃ T : PolyTiling (2 + 2 + 2 + 2 + 2 + 2) 6, RegularPQ T.C ∧ Concl9 T.C T.P) := by
  obtain ⟨h1, h2, h3, h4, ⟨T5, r5, c5⟩, h6, h7, h8, h9⟩ := Erdos634.Laczkovich9z2.thm21_each_conclusion_attained
  refine ⟨h1, h2, h3, h4, ⟨T5, r5, ?_⟩, h6, h7, h8, h9⟩
  obtain ⟨P', x, y, rev, hc, -, ho, hl⟩ := concl5_to_lit _ _ c5
  exact ⟨P', x, y, rev, hc, ho, hl⟩

end Erdos634.Draft.LaczFormal.REG6

#print axioms Erdos634.Draft.LaczFormal.REG6.theorem21_literal
#print axioms Erdos634.Draft.LaczFormal.REG6.thm21_branch_table
