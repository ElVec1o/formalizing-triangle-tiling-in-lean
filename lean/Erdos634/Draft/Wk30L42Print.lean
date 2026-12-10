import Mathlib
import Erdos634.Draft.LaczFormalRG9Flow

/-!
# Wk30L42Print: DCG 48 (2012), Lemma 4.2 with the print's hypotheses, region level (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 4.2, Fig. 2), Beeson, Beeson-Zhang.

Printed statement (p. 346): "Lemma 4.2.  Suppose that a is not a linear combination of b and c with nonnegative rational coefficients.  If V is a normal vertex and V is the endpoint of an edge of
Gamma_a, then at least one edge of Gamma_a starts from V."  "Normal": `p = r` in the equation `p(alpha+beta) + r gamma = delta` at `V` of the regular tiling.

The Wk28 note said that the Lean forms (`head_out_edge`, `ga_head_out`, `GE_indegree`) give Gamma_a OR Gamma_k and need `HalfPlaneArith`; that the literal Gamma_a-only form needs the print's Fig. 2
argument.  Finding: the Gamma_a-only conclusion is ALREADY available at a NORMAL vertex, because the parity form `RG9Flow.ga_head_out_loc` (Gamma_a only, no Gamma_k, no global arithmetic hypothesis) needs
only `(cnt 1 + cnt 2) % 2 = 0` at the head when the half-plane equation `sum cnt_l angle_l = pi` holds, and for a normal vertex (`#alpha = #beta = #gamma = c`) the equation reads `c (alpha+beta+gamma) = pi`,
so `c = 1` and `(1 + 1) % 2 = 0`.  `lemma42_poly_print` is the print's statement for the region dissection of ANY region with a fan at every vertex (in particular a convex polygon, `hasFansC_poly`).

DIFFERENCES from the print (DIFFERENCE, not MATCH): (1) "normal" is `#alpha = #beta = #gamma` at V (counts), together with the regularity `#alpha = #beta` built into it; (2) the head `V` of an edge of
Gamma_a is the Lean `GaEdge D (slen 0) X V` (one fixed definition of the graph, as in `RG.GaEdge`).
NO WITNESS: the hypothesis `GaEdge` together with `NotComb` has no known instance in a real tiling (recorded 2026-11-16, internal notes: every integer-sided tile fails NotComb; the
known NotComb tilings are translated-parallelogram families, which have no Gamma_a edge).  Like Lemma 4.2 in the print, the statement is used inside proofs by contradiction.  Existence of an instance is undecided,
not proved impossible; no new attempt was made.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk30L42

variable {N : ℕ}

/-- **Printed Lemma 4.2.**  `a = slen 0` is not a nonnegative rational combination of `b, c`; `V = H` is a normal vertex (`#alpha = #beta = #gamma`) and the endpoint of an edge of `Gamma_a`:
then an edge of `Gamma_a` starts from `H`. -/
theorem lemma42_poly_print (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {X H : Plane}
    (hE : GaEdge D.toRegionDissection (slen D 0) X H)
    (hn : cnt D idx H 0 = cnt D idx H 1 ∧ cnt D idx H 0 = cnt D idx H 2) :
    ∃ H', GaEdge D.toRegionDissection (slen D 0) H H' := by
  classical
  have hab : slen D 0 ≠ slen D 1 := by
    intro e; apply hnc 1 1 0 one_pos; rw [e]; simp
  have hac : slen D 0 ≠ slen D 2 := by
    intro e; apply hnc 1 0 1 one_pos; rw [e]; simp
  refine ga_head_out_loc D idx hidx hidxA hnc hab hac hE ?_
  intro hS
  obtain ⟨h01, h02⟩ := hn
  have hsum : D.model.angleAt 0 + D.model.angleAt 1 + D.model.angleAt 2 = Real.pi := by
    have := D.model.angleAt_sum
    simpa [Fin.sum_univ_three] using this
  rw [Fin.sum_univ_three] at hS
  rw [← h01, ← h02] at hS
  have hpi := Real.pi_pos
  have hc1 : (cnt D idx H 0 : ℝ) = 1 := by
    have h : ((cnt D idx H 0 : ℝ) - 1) * Real.pi = 0 := by
      have : (cnt D idx H 0 : ℝ) * D.model.angleAt 0 + cnt D idx H 0 * D.model.angleAt 1 + cnt D idx H 0 * D.model.angleAt 2
          = (cnt D idx H 0 : ℝ) * Real.pi := by rw [← hsum]; ring
      linarith
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h hpi.ne'
  have hc : cnt D idx H 0 = 1 := by exact_mod_cast hc1
  omega

end Wk30L42
end Erdos634.Draft.LaczFormal.RG
