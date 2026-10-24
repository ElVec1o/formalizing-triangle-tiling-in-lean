import Mathlib
import Erdos634.Draft.LaczFormalThm21Final
import Erdos634.Draft.LaczFormalCaseIIINote

/-!
# DCG 48 (2012), Theorem 2.1 (v): fixed orientation `q = sin α / sin β` as printed (statement-match fix)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Thm 2.1), Beeson, Beeson-Zhang.
`Thm21Concl` (v) = `Concl5` allows `q = sin0/sin1 ∨ q = sin1/sin0`.  The printed (v) fixes `q = sin α / sin β`.  The hypothesis `RegularPQ`
(#corners of type 0 = #corners of type 1 at every point) is symmetric under swapping the model labels 0, 1, so the printed statement holds
for the model relabelled by `sw01` when it fails for the given labelling.  Without relabelling the fixed orientation is NOT claimed
(it was the former, stronger, unproved form of `Concl5`).
* `thm21_v_orientation` : `Concl5 C P ↔ Concl5P C P ∨ Concl5P (relabel C sw01) P`.
* `theorem21_unconditional_printed_v` : Theorem 2.1 with (v) exactly as printed, up to the labelling swap `sw01` of the two angles `α, β`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

/-- The swap of the model labels 0 and 1 (the angles `α`, `β`). -/
def sw01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

theorem sw01_0 : sw01 0 = 1 := by unfold sw01; decide
theorem sw01_1 : sw01 1 = 0 := by unfold sw01; decide

theorem relabel_sw_angle0 (C : CongruentRegionDissection N) : angleAt (relabel C sw01).model 0 = angleAt C.model 1 := by
  rw [relabel_angleAt, sw01_0]
theorem relabel_sw_angle1 (C : CongruentRegionDissection N) : angleAt (relabel C sw01).model 1 = angleAt C.model 0 := by
  rw [relabel_angleAt, sw01_1]

/-- (v) exactly as printed: `q = sin α / sin β` with `α, β` the model angles at vertices 0, 1. -/
def Concl5P (C : CongruentRegionDissection N) (P : ConvPoly M) : Prop :=
  ∃ k : ℕ, M = 2 * k ∧ 4 ≤ k ∧ RationalPoly P ∧ (∀ i, P.angle i = angleAt C.model 0 + angleAt C.model 1) ∧
    (∀ i : Fin M, P.side i = P.side (i + Fin.ofNat M k)) ∧
    ∃ q : ℝ, q = Real.sin (angleAt C.model 0) / Real.sin (angleAt C.model 1) ∧
    ∃ (s : Fin M) (rev : Bool), ∃ a : ℕ → ℝ, (∀ n, a n = if rev then P.side (s - (Fin.ofNat M n) - 1) else P.side (s + (Fin.ofNat M n))) ∧
      (∀ n, n + 2 < k → a (n + 1) = q * a n) ∧ q ^ (k - 1) * a 0 ≤ a (k - 1)

theorem concl5P_to_concl5 {C : CongruentRegionDissection N} {P : ConvPoly M} (h : Concl5P C P) : Concl5 C P := by
  obtain ⟨k, hM, hk, hR, hang, hsym, q, hq, rest⟩ := h
  exact ⟨k, hM, hk, hR, hang, hsym, q, Or.inl hq, rest⟩

/-- **Orientation lemma.** Lean's `Concl5` (q or 1/q) is the printed (v) for the given labelling or for the labelling with `α, β` swapped. -/
theorem thm21_v_orientation (C : CongruentRegionDissection N) (P : ConvPoly M) :
    Concl5 C P ↔ Concl5P C P ∨ Concl5P (relabel C sw01) P := by
  constructor
  · rintro ⟨k, hM, hk, hR, hang, hsym, q, hq, rest⟩
    rcases hq with hq | hq
    · exact Or.inl ⟨k, hM, hk, hR, hang, hsym, q, hq, rest⟩
    · refine Or.inr ⟨k, hM, hk, hR, fun i => ?_, hsym, q, ?_, rest⟩
      · rw [hang i, relabel_sw_angle0, relabel_sw_angle1]; ring
      · rw [relabel_sw_angle0, relabel_sw_angle1]; exact hq
  · rintro (h | ⟨k, hM, hk, hR, hang, hsym, q, hq, rest⟩)
    · exact concl5P_to_concl5 h
    · refine ⟨k, hM, hk, hR, fun i => ?_, hsym, q, Or.inr ?_, rest⟩
      · rw [hang i, relabel_sw_angle0, relabel_sw_angle1]; ring
      · rw [relabel_sw_angle0, relabel_sw_angle1] at hq; exact hq

/-- Theorem 2.1's conclusion with (v) as printed. -/
def Thm21ConclP (C : CongruentRegionDissection N) (P : ConvPoly M) : Prop :=
  Concl1 C P ∨ Concl2 C P ∨ Concl3 C P ∨ Concl4 C P ∨ Concl5P C P ∨ Concl6 C P ∨ Concl7 C P ∨ Concl8 C P ∨ Concl9 C P

theorem regularPQ_sw01 {C : CongruentRegionDissection N} (hreg : RegularPQ C) : RegularPQ (relabel C sw01) := by
  obtain ⟨idx, hA, hc⟩ := hreg
  refine regular_relabel C sw01 ⟨idx, hA, fun X => ?_⟩
  rw [sw01_0, sw01_1]; exact (hc X).symm

theorem thm21_concl_printed (C : CongruentRegionDissection N) (P : ConvPoly M) (h : Thm21Concl C P) :
    Thm21ConclP C P ∨ Concl5P (relabel C sw01) P := by
  unfold Thm21Concl at h
  unfold Thm21ConclP
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases (thm21_v_orientation C P).1 h with h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))

/-- **Theorem 2.1 with (v) as printed** (`q = sin α / sin β`): for a regular polygon tiling, either the conclusion (i)-(ix) holds with (v) printed
for the given model labelling, or the model relabelled by the swap `sw01` of `α, β` is again regular and (v) printed holds for it
(the swap is the only freedom in the printed normal form). -/
theorem theorem21_unconditional_printed_v (N M : ℕ) [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C) :
    Thm21ConclP T.C T.P ∨ (RegularPQ (relabel T.C sw01) ∧ Concl5P (relabel T.C sw01) T.P) := by
  rcases thm21_concl_printed T.C T.P (theorem21_unconditional N M T hreg) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨regularPQ_sw01 hreg, h⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.thm21_v_orientation
