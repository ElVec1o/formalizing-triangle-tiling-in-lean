import Erdos634.Draft.Wk49D
import Erdos634.Draft.LaczFormalDCG19Ear71

/-!
# Wk50A: normalisation of the pattern by rotation (DCG 19 Lemma 7, atom R0)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
* `rotPoly A s`: the admissible polygon `A` listed from the vertex `s` (`rotLoop`); it is again admissible (`ccw`, the four angle values, `half` are rotation invariant).
* `rotPoly_cl`: its 0-1 sequence is `A.cl.rotate s.val`.
* `exists_normalized`: if `A.cl` is a rotation of a list `pat`, there is an admissible `B` with `B.cl = pat`, the same vertex set listed from another start, the same region and winding.
This lets the reduction `RedHyp'` assume that the pattern `false :: true :: y :: t` sits at the indices `0, 1`.
-/

namespace Erdos634.Draft.Wk50

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49
open Erdos634.Draft.Wk25Shoe (shoe)

theorem intAngle_rot {n : ℕ} [NeZero n] (v : Fin n → Plane) (s j : Fin n) :
    intAngle (fun i => v (i + s)) j = intAngle v (j + s) := by
  have e1 : j - 1 + s = j + s - 1 := by abel
  have e2 : j + 1 + s = j + s + 1 := by abel
  unfold intAngle
  simp only [e1, e2]

theorem cls_rot (δ : ℝ) {n : ℕ} [NeZero n] (v : Fin n → Plane) (s j : Fin n) :
    cls δ (fun i => v (i + s)) j = cls δ v (j + s) := by
  unfold cls
  rw [intAngle_rot]

/-- the polygon listed from the vertex `s` -/
noncomputable def rotPoly {γ δ : ℝ} (A : PolyA γ δ) (s : Fin A.N) : PolyA γ δ where
  N := A.N
  inst := A.inst
  P := rotLoop A.P s
  adm :=
    { ccw := by
        have h := A.adm.ccw
        have := Erdos634.Draft.Wk25Shoe.shoe_rot A.P.v s
        show 0 < shoe (fun i => A.P.v (i + s))
        rw [this]; exact h
      ang := fun j => by
        show _ = _ ∨ _ = _ ∨ _ = _ ∨ _ = _
        have := A.adm.ang (j + s)
        simp only [rotLoop, intAngle_rot]
        exact this
      half := by
        have h := A.adm.half
        have hc : (Finset.univ.filter fun j => cls δ (rotLoop A.P s).v j = false).card =
            (Finset.univ.filter fun j => cls δ A.P.v j = false).card := by
          refine Finset.card_equiv (Equiv.addRight s) ?_
          intro i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
          show cls δ (fun i => A.P.v (i + s)) i = false ↔ cls δ A.P.v (i + s) = false
          rw [cls_rot]
        show (Finset.univ.filter fun j => cls δ (rotLoop A.P s).v j = false).card * 2 = A.N
        rw [hc]; exact h }

theorem rotPoly_v {γ δ : ℝ} (A : PolyA γ δ) (s j : Fin A.N) : (rotPoly A s).P.v j = A.P.v (j + s) := rfl

theorem rotPoly_cl {γ δ : ℝ} (A : PolyA γ δ) (s : Fin A.N) : (rotPoly A s).cl = A.cl.rotate s.val := by
  have h3 : 0 < A.N := Nat.pos_of_ne_zero (NeZero.ne A.N)
  apply List.ext_getElem
  · simp [PolyA.cl, rotPoly]
  · intro k h1 h2
    have hk : k < A.N := by simpa [PolyA.cl, rotPoly] using h1
    simp only [PolyA.cl, List.getElem_ofFn, List.getElem_rotate, List.length_ofFn]
    show cls δ (fun i => A.P.v (i + s)) ⟨k, hk⟩ = cls δ A.P.v _
    rw [cls_rot]
    congr 2

theorem exists_normalized {γ δ : ℝ} (A : PolyA γ δ) (pat : List Bool) (h : A.cl.IsRotated pat) :
    ∃ s : Fin A.N, (rotPoly A s).cl = pat := by
  obtain ⟨n, hn⟩ := h
  have h3 : 0 < A.N := Nat.pos_of_ne_zero (NeZero.ne A.N)
  refine ⟨⟨n % A.N, Nat.mod_lt _ h3⟩, ?_⟩
  rw [rotPoly_cl]
  have hl : A.cl.length = A.N := by simp [PolyA.cl]
  show A.cl.rotate (n % A.N) = pat
  rw [← hl, List.rotate_mod, hl] at *
  exact hn

/-- the winding number and the region of the rotated polygon are those of `A` -/
theorem rotPoly_region {γ δ : ℝ} (A : PolyA γ δ) (s : Fin A.N) : loopRegion (rotPoly A s).P = loopRegion A.P :=
  loopRegion_rot A.P s

theorem rotPoly_windP {γ δ : ℝ} (A : PolyA γ δ) (s : Fin A.N) (z : Plane) :
    Erdos634.Draft.LaczFormal.WN.windP (rotPoly A s).P.v z = Erdos634.Draft.LaczFormal.WN.windP A.P.v z :=
  windP_rot A.P s z

end Erdos634.Draft.Wk50
