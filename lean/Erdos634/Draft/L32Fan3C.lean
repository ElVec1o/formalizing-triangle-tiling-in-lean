import Mathlib
import Erdos634.Draft.L32Fan3B

/-!
# DCG 48 (2012) Remark 2.3, N = 3, part C: the statement

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3, Lemma 3.2), Beeson-Zhang.  Formalization debt.

`remark23_N3`: for every `t > 0` the triangle `A_t = (-1,0),(1,0),(0,t)` has an irregular tiling (as a `PolyTiling 2 3`, identity
vertex correspondence, angle-preserving) by two congruent triangles; the multiset of angles of `A_t` (a similarity invariant) is
injective in `t`; hence the family has cardinality of the continuum (`Cardinal.mk` of the range of the invariant).
Only the case N = 3 of the print's "for every N" (see `L32Fan4` for N = 4, NOTES for N >= 5).
-/

namespace Erdos634.Draft.L32Fan3

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Thm21 Cardinal

theorem ms_inj {a b : ℝ} (h : ({a, a, Real.pi - 2 * a} : Multiset ℝ) = {b, b, Real.pi - 2 * b}) : a = b := by
  have hb : b ∈ ({a, a, Real.pi - 2 * a} : Multiset ℝ) := by rw [h]; simp
  have ha : a ∈ ({b, b, Real.pi - 2 * b} : Multiset ℝ) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb ha
  rcases ha with ha | ha | ha
  · exact ha
  · exact ha
  · rcases hb with hb | hb | hb
    · exact hb.symm
    · exact hb.symm
    · -- a = pi - 2b, b = pi - 2a
      have : a = Real.pi / 3 := by linarith
      have : b = Real.pi / 3 := by linarith
      linarith

/-- the similarity invariant: the multiset of angles of the target triangle `A_t`. -/
noncomputable def anglesMS (t : ℝ) (ht : 0 < t) : Multiset ℝ :=
  {angleAt (target t ht) 0, angleAt (target t ht) 1, angleAt (target t ht) 2}

theorem anglesMS_eq (t : ℝ) (ht : 0 < t) :
    anglesMS t ht = {baseAngle t ht, baseAngle t ht, Real.pi - 2 * baseAngle t ht} := by
  unfold anglesMS
  rw [angle1_eq_angle0 t ht, angle2_eq t ht]; rfl

theorem anglesMS_injective : Function.Injective (fun t : Set.Ioi (0:ℝ) => anglesMS t.1 t.2) := by
  intro t s h
  have h' : anglesMS t.1 t.2 = anglesMS s.1 s.2 := h
  rw [anglesMS_eq, anglesMS_eq] at h'
  exact Subtype.ext (baseAngle_injective t.2 s.2 (ms_inj h'))

/-- **DCG 48 (2012) Remark 2.3, case N = 3.** -/
theorem remark23_N3 :
    (∀ (t : ℝ) (ht : 0 < t), ∃ (T : PolyTiling 2 3) (idx : Fin 2 → Equiv.Perm (Fin 3)),
        (∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v) ∧ IrregularIdx T.C idx) ∧
    Function.Injective (fun t : Set.Ioi (0:ℝ) => anglesMS t.1 t.2) ∧
    Cardinal.mk (Set.range (fun t : Set.Ioi (0:ℝ) => anglesMS t.1 t.2)) = Cardinal.continuum := by
  refine ⟨fun t ht => ⟨polyTilingOfTri (dissection t ht), fun _ => 1, idxA t ht, irr t ht⟩, anglesMS_injective, ?_⟩
  rw [Cardinal.mk_range_eq _ anglesMS_injective]
  exact Cardinal.mk_Ioi_real 0

/-- Non-vacuity of the irregularity clause: a concrete instance, `t = 1` (right isosceles). -/
theorem remark23_N3_t1 : ∃ (T : PolyTiling 2 3) (idx : Fin 2 → Equiv.Perm (Fin 3)),
    (∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v) ∧ IrregularIdx T.C idx :=
  remark23_N3.1 1 one_pos

end Erdos634.Draft.L32Fan3

#print axioms Erdos634.Draft.L32Fan3.remark23_N3
