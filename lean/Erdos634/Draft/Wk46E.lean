import Mathlib
import Erdos634.Draft.Wk46C
import Erdos634.Draft.Wk46D

/-!
# Wk46E: Laczkovich, Combinatorica 10 (1990), Theorem 20 (ii), as printed, for convex polygons (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Definition 17, 18, Lemma 19, Theorem 14, Theorem 20, p. 293-294), Beeson-Zhang (corpus machinery).

Printed Theorem 20: "Suppose that the triangle `Delta` tiles the convex polygon `P`.  Then we have (i) `F_P subset F_Delta`, (ii) `t_P = t_Delta <= r_Delta <= 2`, ..."
Printed proof of (ii): "`F_Delta = Q(cos a sin b / sin g, sin a sin b / sin g)`.  Then, by Theorem 14, `F_Delta` is an algebraic extension of `F_P` and hence `t_P = t_Delta`.  Now (ii) follows from Lemma 19."

Formalization (same data as `Wk42C.thm20_i`).  `D : SimRD N` with `D.region = P.carrier` ("`Delta = D.model` tiles `P`": similar tiles of any size, reflections allowed), `P : ConvPoly M`
(the print's convex polygon, strictly convex), `E` a similarity with `E(P)` having two distinct rational vertices (Definition 18: `P'`), `F_P = FPoly P E` (field of the vertex coordinates of `P'`),
`T'` a triangle with the angles of `Delta` and two distinct rational vertices, `F_Delta = FP T'` (Definition 18 for a triangle), `t = Algebra.trdeg Q`, `r_Delta = rAng` (Definition 17).
* `thm20_ii`: `t_P = t_Delta`, `t_Delta <= r_Delta`, `r_Delta <= 2`; the last two are `Wk37L19C.lemma19`.
* `t_P = t_Delta` is `Wk46D.trdeg_eq_of_gen` (algebraic extension) with Theorem 14 for the copy (`Wk46C.model_cot_alg`, from `Wk45G.thm14_convex`) and `F_P <= F_Delta = Q(cot ...)` (`Wk42C.thm20_i`).
Scope: convex `P` only (the print's Theorem 20 is for convex polygons), so item 12 (non-convex Theorem 14) is NOT needed.
-/

open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Laczkovich9z3 (IsSim)
open Erdos634.Draft.LaczFormal.Thm21 (ConvPoly)
open Erdos634.Draft.LaczFormal.RG (SimRD)
open Erdos634.Draft.Wk37L19C (FP RatPt)
open Erdos634.Draft.Wk37L19B (rAng)
open Erdos634.Draft.Wk42C (FPoly)
open Erdos634.Draft.Wk42A (cotField)

namespace Erdos634.Draft.Wk46E

/-- `t_P = t_Delta` -/
theorem trdeg_P_eq_Delta {N M : ℕ} [NeZero M] (D : SimRD N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    {r : ℝ} (E : Plane ≃ᵃ[ℝ] Plane) (hE : IsSim r E)
    (i j : Fin M) (hij : i ≠ j) (hi : RatPt (E (P.v i))) (hj : RatPt (E (P.v j)))
    (T' : Tri) (hT' : ∀ k, T'.angleAt k = D.model.angleAt k)
    (a b : Fin 3) (hab : a ≠ b) (ha : RatPt (T'.pts a)) (hb : RatPt (T'.pts b)) :
    Algebra.trdeg ℚ (FPoly P E) = Algebra.trdeg ℚ (FP T') := by
  obtain ⟨hle, heq⟩ := Erdos634.Draft.Wk42C.thm20_i D P hreg E hE i j hij hi hj T' hT' a b hab ha hb
  have hcot : cotField D.model = IntermediateField.adjoin ℚ
      (Set.range (fun k : Fin 3 => Erdos634.Laczkovich.L1990A.lcot (D.model.angleAt k))) := rfl
  have hle' : FPoly P E ≤ IntermediateField.adjoin ℚ
      (Set.range (fun k : Fin 3 => Erdos634.Laczkovich.L1990A.lcot (D.model.angleAt k))) := by
    rw [← hcot, ← heq]; exact hle
  have h := Erdos634.Draft.Wk46D.trdeg_eq_of_gen (FPoly P E)
    (Set.range (fun k : Fin 3 => Erdos634.Laczkovich.L1990A.lcot (D.model.angleAt k))) hle'
    (by rintro _ ⟨k, rfl⟩; exact Erdos634.Draft.Wk46C.model_cot_alg D P hreg E hE k)
  rw [heq, hcot]
  exact h.symm

/-- **Laczkovich, Combinatorica 10 (1990), Theorem 20 (ii), as printed (convex `P`)**: `t_P = t_Delta <= r_Delta <= 2`. -/
theorem thm20_ii {N M : ℕ} [NeZero M] (D : SimRD N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    {r : ℝ} (E : Plane ≃ᵃ[ℝ] Plane) (hE : IsSim r E)
    (i j : Fin M) (hij : i ≠ j) (hi : RatPt (E (P.v i))) (hj : RatPt (E (P.v j)))
    (T' : Tri) (hT' : ∀ k, T'.angleAt k = D.model.angleAt k)
    (a b : Fin 3) (hab : a ≠ b) (ha : RatPt (T'.pts a)) (hb : RatPt (T'.pts b)) :
    Algebra.trdeg ℚ (FPoly P E) = Algebra.trdeg ℚ (FP T') ∧
      Algebra.trdeg ℚ (FP T') ≤ (rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) : Cardinal) ∧
      rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) ≤ 2 := by
  refine ⟨trdeg_P_eq_Delta D P hreg E hE i j hij hi hj T' hT' a b hab ha hb, ?_⟩
  exact Erdos634.Draft.Wk37L19C.lemma19 D.model T' hT' a b hab ha hb

end Erdos634.Draft.Wk46E

#print axioms Erdos634.Draft.Wk46E.trdeg_P_eq_Delta
#print axioms Erdos634.Draft.Wk46E.thm20_ii
