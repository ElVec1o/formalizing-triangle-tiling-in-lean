import Mathlib
import Erdos634.Draft.LaczFormal1990Z

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part Z2: witnesses for the hypotheses of the rectangle machinery

NOTE, UNAUDITED.  The unit square cut along its diagonal (`sqR`, `sqC`: two congruent right isosceles triangles) is an actual
`CongruentRegionDissection` of `Rect 1 1`; `sqR_chain` (bottom chain of tile edges, `exists_chain`) and `witness_coords`
(all vertex coordinates lie in the cotangent field of the model, `coords_in_cotField`) exhibit instances of the hypotheses of
`L1990N.exists_chain` and `L1990R.coords_in_cotField`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990O Erdos634.Laczkovich.L1990R MeasureTheory Erdos634.Laczkovich.L1990L

namespace Erdos634.Laczkovich.L1990Z

theorem one_ne : (1 : ℝ) * 1 ≠ 0 := by norm_num

/-- the unit square cut along its diagonal. -/
noncomputable def sqR : RegionDissection 2 where
  region := Rect 1 1
  tile := ![triA 1 1 one_ne, triB 1 1 one_ne]
  covers := by
    rw [rect_eq_union 1 1 one_pos one_pos one_ne]
    ext z
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  interiors_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint (interior (triA 1 1 one_ne).carrier) (interior (triB 1 1 one_ne).carrier)
      rw [Set.disjoint_iff]
      rintro z ⟨h1, h2⟩
      have hW : IsOpen (interior (triA 1 1 one_ne).carrier ∩ interior (triB 1 1 one_ne).carrier) :=
        isOpen_interior.inter isOpen_interior
      have hpos := hW.measure_pos volume ⟨z, h1, h2⟩
      have hnull := inter_null 1 1 one_ne
      have := measure_mono (μ := volume) (show interior (triA 1 1 one_ne).carrier ∩ interior (triB 1 1 one_ne).carrier ⊆
        (triA 1 1 one_ne).carrier ∩ (triB 1 1 one_ne).carrier from Set.inter_subset_inter interior_subset interior_subset)
      rw [hnull] at this
      exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)
    · show Disjoint (interior (triB 1 1 one_ne).carrier) (interior (triA 1 1 one_ne).carrier)
      rw [Set.disjoint_iff]
      rintro z ⟨h1, h2⟩
      have hW : IsOpen (interior (triA 1 1 one_ne).carrier ∩ interior (triB 1 1 one_ne).carrier) :=
        isOpen_interior.inter isOpen_interior
      have hpos := hW.measure_pos volume ⟨z, h2, h1⟩
      have hnull := inter_null 1 1 one_ne
      have := measure_mono (μ := volume) (show interior (triA 1 1 one_ne).carrier ∩ interior (triB 1 1 one_ne).carrier ⊆
        (triA 1 1 one_ne).carrier ∩ (triB 1 1 one_ne).carrier from Set.inter_subset_inter interior_subset interior_subset)
      rw [hnull] at this
      exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)
    · exact absurd rfl hij

theorem sqR_region : sqR.region = Rect 1 1 := rfl

/-- witness for the chain machinery: the unit square has a chain of bottom edges. -/
theorem sqR_chain : ∃ l, Chain sqR 1 0 l := exists_chain sqR_region zero_le_one zero_le_one


theorem triB_congr_triA : (triB 1 1 one_ne).Congruent (triA 1 1 one_ne) := by
  refine Erdos634.SssCongruent.congruent_of_dist_perm (Equiv.swap (1 : Fin 3) 2) (fun i j => ?_)
  have hd : ∀ x₁ y₁ x₂ y₂ : ℝ, dist (mkPt x₁ y₁) (mkPt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    intro x₁ y₁ x₂ y₂
    rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have s0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  fin_cases i <;> fin_cases j <;> simp [triA_pts, triB_pts, hd, s0, s1, s2] <;> norm_num

/-- the unit square as a congruent region dissection (two right isosceles triangles). -/
noncomputable def sqC : CongruentRegionDissection 2 where
  toRegionDissection := sqR
  model := triA 1 1 one_ne
  tiles_congruent := by
    intro i
    fin_cases i
    · exact Erdos634.Geometry.Tri.Congruent.refl _
    · exact triB_congr_triA

theorem sqC_region : sqC.region = Rect 1 1 := rfl

/-- **Witness**: the hypotheses of `coords_in_cotField` (and of `exists_chain`, `side_lemma_chain`'s setting) are satisfied by an
actual congruent dissection of a rectangle: all its vertex coordinates lie in the cotangent field of its model. -/
theorem witness_coords (i : Fin 2) (k : Fin 3) (v : Fin 2) : (sqC.tile i).pts k v ∈ cotFieldOf sqC.model :=
  coords_in_cotField sqC one_pos one_pos sqC_region (Subfield.one_mem _) i k v

end Erdos634.Laczkovich.L1990Z
