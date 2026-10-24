-- Draft/LaczFormalREG8L1117I.lean -- BM-L1117 chunk I: c-step counting and the BASE PIGEONHOLE (printed last paragraph of the proof).
--   `ccs C L`: the number of c-steps (steps of length `c`) of a walk: the formal content of "X = pa + qb + c / Y = ua + vb + wc" (boundary tilings correspond).
--   `base_pigeon`: if the first and the last step of the base walk are c steps (the corner tiles of T1 at A and at C have their c edge on AC), and the base has at most two c steps, we get a
--   contradiction: the tile after the first step has its alpha corner at the junction R (`first_flavor`), the tile before the last step has its alpha corner at S (`last_flavor`), all the
--   steps in between have a gamma corner at an end, hence (`walk_gamma_tail`, at most one gamma per vertex) at their tail, contradicting alpha at R.
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117H

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

/-- The number of c-steps of a walk. -/
noncomputable def ccs (C : CongruentRegionDissection N) (L : List (Fin N × Plane × Plane)) : ℕ :=
  (L.filter (fun e => decide (dist e.2.1 e.2.2 = slen C 2))).length

theorem ccs_append (C : CongruentRegionDissection N) (L1 L2 : List (Fin N × Plane × Plane)) : ccs C (L1 ++ L2) = ccs C L1 + ccs C L2 := by
  simp [ccs, List.filter_append]

theorem ccs_cons (C : CongruentRegionDissection N) (e : Fin N × Plane × Plane) (L : List (Fin N × Plane × Plane)) :
    ccs C (e :: L) = (if dist e.2.1 e.2.2 = slen C 2 then 1 else 0) + ccs C L := by
  have := ccs_append C [e] L
  simp only [List.singleton_append] at this
  rw [this]
  unfold ccs
  by_cases h : dist e.2.1 e.2.2 = slen C 2 <;> simp [h]

theorem ccs_single (C : CongruentRegionDissection N) (e : Fin N × Plane × Plane) (h : dist e.2.1 e.2.2 = slen C 2) : ccs C [e] = 1 := by
  have := ccs_cons C e []
  rw [if_pos h] at this
  simpa [ccs] using this

theorem ccs_zero_iff (C : CongruentRegionDissection N) (L : List (Fin N × Plane × Plane)) : ccs C L = 0 ↔ ∀ e ∈ L, dist e.2.1 e.2.2 ≠ slen C 2 := by
  unfold ccs
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp

theorem fin3_c_labels : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → c = 2 → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

/-- The labels at the two ends of a c step. -/
theorem c_step_labels {C : CongruentRegionDissection N} {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    {j : Fin N} {d : V2} {U U' : Plane} (hS : TriStep (C.tile j) d U U') (hc : dist U U' = slen C 2) :
    ∃ kk f : Fin 3, (C.tile j).pts kk = U ∧ (C.tile j).pts f = U' ∧ f ≠ kk ∧ ((idx j kk = 0 ∧ idx j f = 1) ∨ (idx j kk = 1 ∧ idx j f = 0)) := by
  obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, hg⟩ := step_label_of_len S hS hc
  refine ⟨kk, f, hk, hf, hfk, fin3_c_labels _ _ _ (fun h => hfk ((idx j).injective h).symm) (fun h => hgk ((idx j).injective h).symm)
    (fun h => hgf ((idx j).injective h).symm) hg⟩

/-- At a vertex with no beta and no gamma corner every tile corner is an alpha corner. -/
theorem corner_label_zero {C : CongruentRegionDissection N} {idx : Fin N → Equiv.Perm (Fin 3)} {X : Plane} (h1 : cnt C idx X 1 = 0) (h2 : cnt C idx X 2 = 0)
    {j : Fin N} {kk : Fin 3} (hk : (C.tile j).pts kk = X) : idx j kk = 0 := by
  have hx : idx j kk = 0 ∨ idx j kk = 1 ∨ idx j kk = 2 := by
    generalize idx j kk = x; revert x; decide
  rcases hx with h | h | h
  · exact h
  · have := cnt_pos_of_corner_h1 C idx hk h; omega
  · have := cnt_pos_of_corner_h1 C idx hk h; omega

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.ccs_cons
#print axioms Erdos634.Draft.LaczFormal.RG.c_step_labels
#print axioms Erdos634.Draft.LaczFormal.RG.corner_label_zero
