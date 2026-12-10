import Mathlib
import Erdos634.Draft.Wk67A

/-!
# Wk67B: the shapes of the exceptional cases (v), (vii), (viii), (ix) of Theorem 2.1 form a finite set for a fixed polygon (DCG 48 (2012), proof of Theorem 3.1)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, proof of Theorem 3.1, p. 336: "there are infinitely many triples ... in particular, there are such triples
different from those listed in cases (v), (vii), (viii) and (ix) of Theorem 2.1.  (Note that in (v) of Theorem 2.1 the triple (alpha, beta, gamma) is uniquely determined.
Indeed, gamma must be equal to 2 pi/N, and then the condition sin alpha / sin beta = q determines alpha and beta as well.)"), Beeson, Beeson-Zhang (framework `Thm21Def`).

PRINTED STEP.  For a fixed convex polygon `A` only finitely many triples (alpha, beta, gamma) can occur in the cases (v), (vii), (viii), (ix).

LEAN (`exc_finite`): for `P : ConvPoly M`, the set of shapes `shape C` of all `C : CongruentRegionDissection N` (any `N`) with `Concl5 C P`, `Concl7 C P`, `Concl8 C P`
or `Concl9 C P` is finite.  Cases (vii), (viii), (ix): one explicit shape each.  Case (v): `alpha + beta` is the common polygon angle, `gamma = pi - (alpha+beta)`, and
`q = a_2/a_1` is a quotient of two sides of `P` (finitely many), which determines `alpha` (`ratio_unique`: `sin x sin (S - y) - sin y sin (S - x) = sin S sin (x - y)`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
  Erdos634.Laczkovich9z6 Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.Wk67

theorem shape_eq_cons {N : ℕ} (C : CongruentRegionDissection N) :
    shape C = angleAt C.model 0 ::ₘ angleAt C.model 1 ::ₘ {angleAt C.model 2} := by
  rw [shape_eq_map]
  have : (Finset.univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ {2} := by decide
  rw [this]
  simp only [Multiset.map_cons, Multiset.map_singleton]

/-- the angle `x` is determined by `x + y = S` and `sin x = r sin y` -/
theorem ratio_unique (S x y x' y' r : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hS : x + y = S) (hS' : x' + y' = S) (hSpi : S < Real.pi)
    (h : Real.sin x = r * Real.sin y) (h' : Real.sin x' = r * Real.sin y') : x = x' := by
  have hSpos : 0 < S := by linarith
  have hsS : 0 < Real.sin S := Real.sin_pos_of_pos_of_lt_pi hSpos hSpi
  have ey : y = S - x := by linarith
  have ey' : y' = S - x' := by linarith
  subst ey ey'
  have key : Real.sin x * Real.sin (S - x') - Real.sin x' * Real.sin (S - x) = Real.sin S * Real.sin (x - x') := by
    have e1 : Real.sin (S - x') = Real.sin S * Real.cos x' - Real.cos S * Real.sin x' := Real.sin_sub _ _
    have e2 : Real.sin (S - x) = Real.sin S * Real.cos x - Real.cos S * Real.sin x := Real.sin_sub _ _
    have e3 : Real.sin (x - x') = Real.sin x * Real.cos x' - Real.cos x * Real.sin x' := Real.sin_sub _ _
    rw [e1, e2, e3]; ring
  have hz : Real.sin S * Real.sin (x - x') = 0 := by
    rw [← key, h, h']; ring
  have hz' : Real.sin (x - x') = 0 := by
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 hsS.ne'
    · exact h0
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (x := x - x') (by linarith) (by linarith)).mp hz'
  linarith

/-- the possible shapes of case (v) with ratio `r` -/
def T5 {M : ℕ} [NeZero M] (P : ConvPoly M) (r : ℝ) : Set (Multiset ℝ) :=
  {m | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y = P.angle 0 ∧ P.angle 0 < Real.pi ∧ Real.sin x = r * Real.sin y ∧
    m = x ::ₘ y ::ₘ {Real.pi - P.angle 0}}

theorem T5_subsingleton {M : ℕ} [NeZero M] (P : ConvPoly M) (r : ℝ) : (T5 P r).Subsingleton := by
  rintro m ⟨x, y, hx, hy, hs, hlt, h, rfl⟩ m' ⟨x', y', hx', hy', hs', -, h', rfl⟩
  have := ratio_unique _ x y x' y' r hx hy hx' hy' hs (by rw [hs']) hlt h h'
  subst this
  have : y = y' := by linarith
  subst this
  rfl

/-- the quotients of two sides of `P` -/
def sideRatios {M : ℕ} [NeZero M] (P : ConvPoly M) : Set ℝ := Set.range (fun p : Fin M × Fin M => P.side p.2 / P.side p.1)

theorem sideRatios_finite {M : ℕ} [NeZero M] (P : ConvPoly M) : (sideRatios P).Finite := Set.finite_range _

theorem side_pos {M : ℕ} [NeZero M] (P : ConvPoly M) (i : Fin M) : 0 < P.side i :=
  dist_pos.mpr (Erdos634.Draft.Wk45B.edge_ne P i)

theorem concl5_shape_mem {M N : ℕ} [NeZero M] (P : ConvPoly M) (C : CongruentRegionDissection N) (h : Concl5 C P) :
    shape C ∈ ⋃ r ∈ sideRatios P, T5 P r := by
  obtain ⟨k, hMk, hk4, -, hang, -, q, hq, s, rev, a, ha, hgeo, -⟩ := h
  have g0 := hgeo 0 (by omega)
  have hsum : angleAt C.model 0 + angleAt C.model 1 + angleAt C.model 2 = Real.pi :=
    Erdos634.Draft.LaczFormal.angleAt_sum C.model
  have p0 : 0 < angleAt C.model 0 := Erdos634.MarchFlank.cornerAngle_pos C.model 0
  have p1 : 0 < angleAt C.model 1 := Erdos634.MarchFlank.cornerAngle_pos C.model 1
  have p2 : 0 < angleAt C.model 2 := Erdos634.MarchFlank.cornerAngle_pos C.model 2
  have hA : P.angle 0 = angleAt C.model 0 + angleAt C.model 1 := hang 0
  have hside : ∀ n, ∃ j, a n = P.side j := by
    intro n
    rw [ha n]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨j0, e0⟩ := hside 0
  obtain ⟨j1, e1⟩ := hside (0 + 1)
  have hqr : q ∈ sideRatios P := by
    refine ⟨(j0, j1), ?_⟩
    show P.side j1 / P.side j0 = q
    have h0 : a 0 ≠ 0 := by rw [e0]; exact (side_pos P j0).ne'
    rw [← e1, ← e0, g0]
    exact mul_div_cancel_right₀ q h0
  rw [shape_eq_cons]
  simp only [Set.mem_iUnion]
  refine ⟨q, hqr, ?_⟩
  have hlt : P.angle 0 < Real.pi := by rw [hA]; linarith
  rcases hq with hq | hq
  · refine ⟨angleAt C.model 0, angleAt C.model 1, p0, p1, hA.symm, hlt, ?_, ?_⟩
    · have h1 := Real.sin_pos_of_pos_of_lt_pi p1 (by linarith)
      rw [hq]; field_simp
    · congr 3
      rw [hA]; linarith
  · refine ⟨angleAt C.model 1, angleAt C.model 0, p1, p0, by linarith, hlt, ?_, ?_⟩
    · have h1 := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith)
      rw [hq]; field_simp
    · rw [Multiset.cons_swap]
      congr 3
      rw [hA]; linarith

/-- the exceptional shapes of cases (vii), (viii), (ix) -/
noncomputable def s7 (M : ℕ) : Multiset ℝ := (Real.pi / 2 - Real.pi / M) ::ₘ (Real.pi / 2 - Real.pi / M) ::ₘ {2 * Real.pi / M}
noncomputable def s8 : Multiset ℝ := (Real.pi / 6) ::ₘ (Real.pi / 6) ::ₘ {2 * Real.pi / 3}
noncomputable def s9 : Multiset ℝ := (Real.pi / 6) ::ₘ (Real.pi / 2) ::ₘ {Real.pi / 3}

/-- **Finitely many exceptional shapes for a fixed polygon.** -/
theorem exc_finite {M : ℕ} [NeZero M] (P : ConvPoly M) :
    {m : Multiset ℝ | ∃ (N : ℕ) (C : CongruentRegionDissection N), m = shape C ∧
      (Concl5 C P ∨ Concl7 C P ∨ Concl8 C P ∨ Concl9 C P)}.Finite := by
  have hfin : ((⋃ r ∈ sideRatios P, T5 P r) ∪ {s7 M, s8, s9}).Finite :=
    ((sideRatios_finite P).biUnion (fun r _ => (T5_subsingleton P r).finite)).union (Set.toFinite _)
  refine hfin.subset ?_
  rintro m ⟨N, C, rfl, h5 | h7 | h8 | h9⟩
  · exact Or.inl (concl5_shape_mem P C h5)
  · right
    obtain ⟨-, -, hab, h0, h2⟩ := h7
    have h1 : angleAt C.model 1 = Real.pi / 2 - Real.pi / M := hab.symm.trans h0
    left
    rw [shape_eq_cons, h0, h1, h2]; rfl
  · right
    obtain ⟨-, -, -, h0, h1, h2⟩ := h8
    right; left
    rw [shape_eq_cons, h0, h1, h2]; rfl
  · right
    obtain ⟨-, -, -, h2, h01⟩ := h9
    right; right
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [shape_eq_cons, h0, h1, h2]; rfl
    · rw [shape_eq_cons, h0, h1, h2, Multiset.cons_swap]; rfl

#print axioms Erdos634.Draft.Wk67.ratio_unique
#print axioms Erdos634.Draft.Wk67.concl5_shape_mem
#print axioms Erdos634.Draft.Wk67.exc_finite

end Erdos634.Draft.Wk67
