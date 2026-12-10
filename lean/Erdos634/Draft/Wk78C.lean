import Erdos634.Draft.LaczFormalRGCorner
import Erdos634.Draft.LaczFormalRGCaseVWit
import Erdos634.Draft.Wk78B

/-!
# Wk78C: Laczkovich DCG 48 (2012), Lemma 9.1 (i), (ii), (iii), as one statement

Printed: "Suppose that `gamma = pi/2` and `a` is not a linear combination of `b` and `c` with nonnegative rational coefficients.
Then (i) the out-degree of `Gamma_a` equals the in-degree at each vertex; (ii) no edge of `Gamma_a` starts from the boundary of `A`;
and (iii) the length of one of the sides of `A` is an integer multiple of `a`."  Standing: regular tiling of the convex polygon `A`.
The Lean pieces (`RG.lemma91_i`, `RG.lemma91_ii`, `RG.some_side_multiple`) existed; this is the assembly in the printed context.

Witness: the 30-60-90 rectangle `[0,1] x [0, sqrt 3]` (`rTilingSqrt3`, `a = sqrt 3`).  (iii) is witnessed non-trivially (side 1 is `1 * a`);
`Gamma_a` is EMPTY there (`sqrt3_Ga_empty`), so (i), (ii) are witnessed only by the empty graph.
Control: not every side is a multiple of `a` (`lemma91_iii_not_all`).

Credit: Laczkovich (DCG 48 (2012), Lemma 9.1), Beeson, Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.  NOTE, UNAUDITED.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21
  Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.Wk78

variable {N M : ℕ} [NeZero M]

/-- **Laczkovich, DCG 48 (2012), Lemma 9.1.** -/
theorem lemma91_printed (T : PolyTiling N M) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v)
    (hregc : ∀ X, cntR T.C idx X 0 = cntR T.C idx X 1)
    (hγ : angleAt T.C.model 2 = Real.pi / 2)
    (hnc : NotComb (slen T.C 0) (slen T.C 1) (slen T.C 2)) :
    (∀ v : ↥(vtxSet T.C.toRegionDissection),
        ((GAset T.C).filter fun e => e.1 = v).card = ((GAset T.C).filter fun e => e.2 = v).card) ∧
    (∀ X H : Plane, X ∉ interior T.P.carrier → ¬ GaEdge T.C.toRegionDissection (slen T.C 0) X H) ∧
    (∃ i : Fin M, ∃ m : ℕ, 0 < m ∧ T.P.side i = m * slen T.C 0) := by
  classical
  haveI : HasFansC T.C.toRegionDissection := hasFansC_poly _ T.P T.region_eq
  have h : CaseV T.C idx := ⟨idx_dist_of_angle T.C idx hidxA, hidxA, hnc, hγ, fun X => hregc X⟩
  refine ⟨lemma91_i T.C idx h.hidx h.hidxA h.hnc h.hab h.hac h.toG.hhp, fun X H hX => ?_,
    some_side_multiple T.C idx h T.P T.region_eq⟩
  exact lemma91_ii T.C idx h.hidx h.hidxA h.hnc h.hab h.hac h.toG.hhp (by rw [T.region_eq]; exact hX)

/-- **Non-vacuity of Lemma 9.1**: all hypotheses hold on the 30-60-90 rectangle, and (iii) gives a side `m * a`. -/
theorem lemma91_witness :
    ∃ i : Fin 4, ∃ m : ℕ, 0 < m ∧ rTilingSqrt3.P.side i = m * slen rTilingSqrt3.C 0 := by
  obtain ⟨idx, hA, hcnt⟩ : RegularPQ rTilingSqrt3.C := rDiss_regular one_pos (Real.sqrt_pos.mpr (by norm_num))
  exact (lemma91_printed rTilingSqrt3 idx hA hcnt (rDiss_gamma one_pos (Real.sqrt_pos.mpr (by norm_num)))
    rTilingSqrt3_notComb).2.2

theorem sqrt3_vertex_boundary {V : Plane} (hv : ∃ j k, (rTilingSqrt3.C.tile j).pts k = V) :
    V ∉ interior rTilingSqrt3.P.carrier := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have strip : ∀ x ∈ rTilingSqrt3.P.carrier, (0 : ℝ) ≤ x 1 ∧ x 1 ≤ Real.sqrt 3 := by
    intro x hx
    have h := (rectPoly_carrier 1 (Real.sqrt 3) one_pos h3 x).mp hx
    exact ⟨h.2.2.1, h.2.2.2⟩
  refine not_interior_of_strip strip ?_
  obtain ⟨j, k, rfl⟩ := hv
  revert k
  change ∀ k : Fin 3, ((![rT0 1 (Real.sqrt 3) one_pos h3, rT1 1 (Real.sqrt 3) one_pos h3] : Fin 2 → Tri) j).pts k 1 = 0 ∨
    ((![rT0 1 (Real.sqrt 3) one_pos h3, rT1 1 (Real.sqrt 3) one_pos h3] : Fin 2 → Tri) j).pts k 1 = Real.sqrt 3
  intro k
  fin_cases j <;> fin_cases k <;> simp [rT0, rT1, mkPt]

/-- **The limit of this witness**: `Gamma_a` is empty on it. -/
theorem sqrt3_Ga_empty (X H : Plane) : ¬ GaEdge rTilingSqrt3.C.toRegionDissection (slen rTilingSqrt3.C 0) X H := by
  intro hE
  have hX := (ga_edge_endpoints _ _ hE).1
  obtain ⟨idx, hA, hcnt⟩ : RegularPQ rTilingSqrt3.C := rDiss_regular one_pos (Real.sqrt_pos.mpr (by norm_num))
  exact (lemma91_printed rTilingSqrt3 idx hA hcnt (rDiss_gamma one_pos (Real.sqrt_pos.mpr (by norm_num)))
    rTilingSqrt3_notComb).2.1 X H (sqrt3_vertex_boundary hX) hE

/-- **Negative control for (iii)**: "one of the sides" cannot be "every side": side `0` (length `1`) is not a multiple `m * a`, `a = sqrt 3`. -/
theorem lemma91_iii_not_all : ¬ ∀ i : Fin 4, ∃ m : ℕ, 0 < m ∧ rTilingSqrt3.P.side i = m * slen rTilingSqrt3.C 0 := by
  intro h
  obtain ⟨m, hm, e⟩ := h 0
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have s0 : rTilingSqrt3.P.side 0 = 1 := by
    show dist (mkPt 0 0) (mkPt 1 0) = 1
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, mkPt]
  have a : slen rTilingSqrt3.C 0 = Real.sqrt 3 := rDiss_slen0 one_pos h3
  rw [s0, a] at e
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

end Erdos634.Draft.LaczFormal.Wk78

#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma91_printed
#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma91_witness
#print axioms Erdos634.Draft.LaczFormal.Wk78.sqrt3_Ga_empty
#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma91_iii_not_all
