import Erdos634.Draft.Wk36A

/-!
# Wk58B: labelled dissections with a defect function, `LD`: gluing adds defects (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, "It is easy to see that the tiling obtained is regular": regularity of the composite is a
cancellation between pieces, not piece by piece); `Wk36A.cntR_union` (counts add) is the gluing fact used.

`LD M0 R d`: a congruent region dissection with model `M0`, region `R`, an angle-preserving vertex labelling `idx`, and `#alpha(X) - #beta(X) = d X` at every point `X`
(`alpha`, `beta` = labels `0`, `1`).  `LD.union` adds defects, `LD.empty`, `ld_tile` (one tile), `LD.regular` (defect zero gives `RegularPQ`).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

/-- labelled congruent dissection of the region `R` with model `M0` and `#alpha - #beta = d` at every point. -/
def LD (M0 : Tri) (R : Set Plane) (d : Plane → ℤ) : Prop :=
  ∃ (N : ℕ) (C : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)),
    C.model = M0 ∧ C.region = R ∧ (∀ i v, angleAt M0 (idx i v) = angleAt (C.tile i) v) ∧
    ∀ X, ((cntR C idx X 0 : ℕ) : ℤ) - ((cntR C idx X 1 : ℕ) : ℤ) = d X

theorem LD.empty (M0 : Tri) : LD M0 ∅ (fun _ => 0) := by
  refine ⟨0, ⟨⟨∅, fun i => i.elim0, by simp, fun i => i.elim0⟩, M0, fun i => i.elim0⟩, fun i => i.elim0, rfl, rfl,
    fun i => i.elim0, fun X => ?_⟩
  unfold cntR
  simp

theorem LD.union {M0 : Tri} {R1 R2 : Set Plane} {d1 d2 : Plane → ℤ} (h1 : LD M0 R1 d1) (h2 : LD M0 R2 d2)
    (hd : Disjoint (interior R1) (interior R2)) : LD M0 (R1 ∪ R2) (fun X => d1 X + d2 X) := by
  obtain ⟨N1, C1, i1, m1, r1, a1, c1⟩ := h1
  obtain ⟨N2, C2, i2, m2, r2, a2, c2⟩ := h2
  have hm : C1.model = C2.model := m1.trans m2.symm
  have hd' : Disjoint (interior C1.region) (interior C2.region) := by rw [r1, r2]; exact hd
  refine ⟨N1 + N2, unionCongruentRegion C1 C2 hm hd', Fin.append i1 i2, m1, ?_, ?_, ?_⟩
  · show C1.region ∪ C2.region = R1 ∪ R2
    rw [r1, r2]
  · intro i v
    induction i using Fin.addCases with
    | left j =>
      rw [ucr_tile_left, Fin.append_left]
      exact a1 j v
    | right j =>
      rw [ucr_tile_right, Fin.append_right]
      exact a2 j v
  · intro X
    rw [Erdos634.Draft.Wk36.cntR_union, Erdos634.Draft.Wk36.cntR_union]
    have e1 := c1 X
    have e2 := c2 X
    push_cast
    linarith

theorem LD.regular {M0 : Tri} {R : Set Plane} (h : LD M0 R (fun _ => 0)) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = M0 ∧ C.region = R ∧ RegularPQ C := by
  obtain ⟨N, C, idx, m, r, a, c⟩ := h
  refine ⟨N, C, m, r, idx, fun i v => ?_, fun X => ?_⟩
  · rw [m]; exact a i v
  · have h' : ((cntR C idx X 0 : ℕ) : ℤ) - ((cntR C idx X 1 : ℕ) : ℤ) = 0 := c X
    omega

theorem perm_pair (π : Equiv.Perm (Fin 3)) (v : Fin 3) :
    (π (v + 1) = π v + 1 ∧ π (v + 2) = π v + 2) ∨ (π (v + 1) = π v + 2 ∧ π (v + 2) = π v + 1) := by
  revert π v; decide

/-- an isometry carrying the vertices of `T` to those of `U` through a permutation `π` carries angles through `π`. -/
theorem angleAt_iso_perm {T U : Tri} (π : Equiv.Perm (Fin 3)) (f : Plane ≃ᵢ Plane) (hf : ∀ k, f (T.pts k) = U.pts (π k))
    (v : Fin 3) : angleAt U (π v) = angleAt T v := by
  have hang := (f.toRealAffineIsometryEquiv.toAffineIsometry).angle_map (T.pts (v + 1)) (T.pts v) (T.pts (v + 2))
  have hang' : EuclideanGeometry.angle (U.pts (π (v + 1))) (U.pts (π v)) (U.pts (π (v + 2))) =
      EuclideanGeometry.angle (T.pts (v + 1)) (T.pts v) (T.pts (v + 2)) := by
    rw [← hf (v + 1), ← hf v, ← hf (v + 2)]
    simpa using hang
  unfold angleAt cornerAngle
  rcases perm_pair π v with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact hang'
  · rw [← h1, ← h2, EuclideanGeometry.angle_comm]; exact hang'

/-- one tile: defect `[pts (pi^-1 0) = X] - [pts (pi^-1 1) = X]`. -/
theorem ld_tile {M0 : Tri} (T : Tri) (π : Equiv.Perm (Fin 3)) (f : Plane ≃ᵢ Plane) (hf : ∀ k, f (T.pts k) = M0.pts (π k)) :
    LD M0 T.carrier (fun X => (if T.pts (π.symm 0) = X then 1 else 0) - (if T.pts (π.symm 1) = X then 1 else 0)) := by
  classical
  let C : CongruentRegionDissection 1 :=
    { region := T.carrier
      tile := fun _ => T
      covers := Set.iUnion_const _
      interiors_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      model := M0
      tiles_congruent := fun _ => ⟨f, π, hf⟩ }
  have hcnt : ∀ X l, cntR C (fun _ => π) X l = if T.pts (π.symm l) = X then 1 else 0 := by
    intro X l
    unfold cntR
    by_cases h : T.pts (π.symm l) = X
    · rw [if_pos h, Finset.card_eq_one]
      refine ⟨(0, π.symm l), ?_⟩
      ext ⟨i, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨Subsingleton.elim _ _, ?_⟩
        rw [← h2]; simp
      · rintro ⟨h1, h2⟩
        subst h2
        exact ⟨h, by simp⟩
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, v⟩ -
      simp only
      rintro ⟨h1, h2⟩
      apply h
      have : π.symm l = v := by rw [← h2]; simp
      rw [this]; exact h1
  refine ⟨1, C, fun _ => π, rfl, rfl, fun i v => angleAt_iso_perm π f hf v, fun X => ?_⟩
  show ((cntR C (fun _ => π) X 0 : ℕ) : ℤ) - ((cntR C (fun _ => π) X 1 : ℕ) : ℤ) =
    (if T.pts (π.symm 0) = X then 1 else 0) - (if T.pts (π.symm 1) = X then 1 else 0)
  rw [hcnt, hcnt]
  split_ifs <;> simp

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.LD.union
#print axioms Erdos634.Draft.Wk58.LD.regular
#print axioms Erdos634.Draft.Wk58.ld_tile
