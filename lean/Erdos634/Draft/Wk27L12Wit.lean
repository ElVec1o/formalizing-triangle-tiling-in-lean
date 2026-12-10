import Mathlib
import Erdos634.Draft.Wk27L12Final
import Erdos634.Draft.LaczFormalDCG19Ear100

/-!
# Wk27L12Wit: a real instance of `laczkovich1990_lemma12` (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 12; DCG 19 (1998), the L-hexagon dissection `DL`), Beeson-Zhang.

Every hypothesis of `Wk27L12Final.laczkovich1990_lemma12` holds in a concrete non-convex situation: the L-shaped hexagon `hexLoop` (a `SimpleLoop 6`, vertices `(0,0),(2,0),(2,1),(1,1),(1,2),(0,2)`, injective, positive
shoelace sum) dissected by the three right isosceles triangles `TA, TB, TC` of `DL` (counterclockwise triples `(ha, hb, hc)`, `oriP > 0`, closed triangles with disjoint interiors covering `loopRegion hexLoop`), `U` the six
vertices, and `phi = id` (a collineation preserving orientation; `Q = hexLoop`).  `lemma12_hexagon` is the conclusion for this data.
`lemma12_hexagon_translated` is the same with the non-identity collineation `phi x = t + x` (translation; the image polygon is `transLoop hexLoop t`).  Not covered: a `phi` that is not an affine map
(the print's field-automorphism collineations of the conjugate tilings are not instantiated here).
-/

namespace Erdos634.Draft.Wk27L12Wit

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.Wk27L12Final

noncomputable def ha : Fin 3 → Plane := ![mkPt 0 0, mkPt 2 1, mkPt 1 2]
noncomputable def hb : Fin 3 → Plane := ![mkPt 2 0, mkPt 1 1, mkPt 0 2]
noncomputable def hc : Fin 3 → Plane := ![mkPt 0 2, mkPt 2 0, mkPt 1 1]

theorem hex_pos : ∀ j, 0 < oriP (ha j) (hb j) (hc j) := by
  intro j
  fin_cases j <;> simp [ha, hb, hc] <;> unfold oriP <;> norm_num [mkPt_zero, mkPt_one]

theorem hex_closedTri : ∀ i : Fin 3, closedTri (ha i) (hb i) (hc i) = (tiles3 i).carrier := by
  intro i
  fin_cases i
  · exact TA_carrier.symm
  · exact TB_carrier.symm
  · exact TC_carrier.symm

theorem hex_cover : (⋃ j, closedTri (ha j) (hb j) (hc j)) = loopRegion hexLoop := by
  rw [← DL_region_eq_loopRegion]
  show _ = ⋃ i, (tiles3 i).carrier
  exact Set.iUnion_congr hex_closedTri

theorem hex_disj : ∀ j k, j ≠ k →
    Disjoint (interior (closedTri (ha j) (hb j) (hc j))) (interior (closedTri (ha k) (hb k) (hc k))) := by
  intro j k hjk
  rw [hex_closedTri j, hex_closedTri k]
  exact DL.interiors_disjoint hjk

theorem hex_shoe : 0 < shoe hexLoop.v := by
  show 0 < shoe hexV
  unfold shoe cc
  simp [Fin.sum_univ_succ, hexV, mkPt_zero, mkPt_one]
  norm_num

noncomputable def hexU : Finset Plane := {mkPt 0 0, mkPt 2 0, mkPt 2 1, mkPt 1 1, mkPt 1 2, mkPt 0 2}

/-- **`laczkovich1990_lemma12` on the L-hexagon with its 3-triangle dissection and `phi = id`.** -/
theorem lemma12_hexagon :
    Erdos634.Draft.Wk25W01Aux.W01 hexLoop.v ∧
    (∀ j k, 0 < oriP (id (ha j)) (id (hb j)) (id (hc j)) → 0 < oriP (id (ha k)) (id (hb k)) (id (hc k)) → j ≠ k →
      Disjoint (interior (closedTri (id (ha j)) (id (hb j)) (id (hc j)))) (interior (closedTri (id (ha k)) (id (hb k)) (id (hc k))))) ∧
    (⋃ j ∈ {j | 0 < oriP (id (ha j)) (id (hb j)) (id (hc j))}, closedTri (id (ha j)) (id (hb j)) (id (hc j))) = loopRegion hexLoop :=
  laczkovich1990_lemma12 hexLoop hexV_inj hex_shoe ha hb hc hex_pos hex_cover hex_disj hexU
    (fun j => by fin_cases j <;> simp [ha, hexU])
    (fun j => by fin_cases j <;> simp [hb, hexU])
    (fun j => by fin_cases j <;> simp [hc, hexU])
    (fun i => by
      show hexV i ∈ hexU
      fin_cases i <;> simp [hexV, hexU])
    id (fun x _ y _ z _ h => h) (fun j => (hex_pos j).le) hexLoop (fun i => rfl) hexV_inj

/-! ## a non-identity collineation: a translation `phi x = t + x` -/

/-- the translate `t + P` of a simple loop. -/
noncomputable def transLoop {n : ℕ} [NeZero n] (P : SimpleLoop n) (t : Plane) : SimpleLoop n where
  v := fun i => t + P.v i
  three_le := P.three_le
  nonadj := by
    intro i j h1 h2 h3
    have hf : Function.Injective (fun x : Plane => t + x) := fun a b h => add_left_cancel h
    show Disjoint (segment ℝ (t + P.v i) (t + P.v (i + 1))) (segment ℝ (t + P.v j) (t + P.v (j + 1)))
    rw [← segment_translate_image, ← segment_translate_image, Set.disjoint_image_iff hf]
    exact P.nonadj i j h1 h2 h3
  adj := by
    intro i
    have hf : Function.Injective (fun x : Plane => t + x) := fun a b h => add_left_cancel h
    show segment ℝ (t + P.v i) (t + P.v (i + 1)) ∩ segment ℝ (t + P.v (i + 1)) (t + P.v (i + 2)) = {t + P.v (i + 1)}
    rw [← segment_translate_image, ← segment_translate_image, ← Set.image_inter hf, P.adj i, Set.image_singleton]

theorem oriP_trans (t a b c : Plane) : oriP (t + a) (t + b) (t + c) = oriP a b c := by
  unfold oriP
  simp only [PiLp.add_apply]
  ring

/-- **`laczkovich1990_lemma12` with a genuine (non-identity) collineation, the translation by `t`**: the image polygon is the translated hexagon. -/
theorem lemma12_hexagon_translated (t : Plane) :
    Erdos634.Draft.Wk25W01Aux.W01 (transLoop hexLoop t).v ∧
    (∀ j k, 0 < oriP (t + ha j) (t + hb j) (t + hc j) → 0 < oriP (t + ha k) (t + hb k) (t + hc k) → j ≠ k →
      Disjoint (interior (closedTri (t + ha j) (t + hb j) (t + hc j))) (interior (closedTri (t + ha k) (t + hb k) (t + hc k)))) ∧
    (⋃ j ∈ {j | 0 < oriP (t + ha j) (t + hb j) (t + hc j)}, closedTri (t + ha j) (t + hb j) (t + hc j)) = loopRegion (transLoop hexLoop t) :=
  laczkovich1990_lemma12 hexLoop hexV_inj hex_shoe ha hb hc hex_pos hex_cover hex_disj hexU
    (fun j => by fin_cases j <;> simp [ha, hexU])
    (fun j => by fin_cases j <;> simp [hb, hexU])
    (fun j => by fin_cases j <;> simp [hc, hexU])
    (fun i => by
      show hexV i ∈ hexU
      fin_cases i <;> simp [hexV, hexU])
    (fun x => t + x)
    (fun x _ y _ z _ h => collinear_of_oriP_zero (by rw [oriP_trans]; exact oriP_zero_of_collinear h))
    (fun j => by rw [oriP_trans]; exact (hex_pos j).le)
    (transLoop hexLoop t) (fun i => rfl) (fun a b h => hexV_inj (add_left_cancel h))

end Erdos634.Draft.Wk27L12Wit

#print axioms Erdos634.Draft.Wk27L12Wit.lemma12_hexagon
#print axioms Erdos634.Draft.Wk27L12Wit.lemma12_hexagon_translated
