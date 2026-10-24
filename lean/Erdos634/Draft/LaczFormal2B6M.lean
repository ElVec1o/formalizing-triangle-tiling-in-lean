import Mathlib
import Erdos634.Draft.LaczFormal2B6L
import Erdos634.Draft.LaczFormal1990Z2

/-!
# Witnesses for the B6 hypotheses: the rectangle `a x b` cut along its diagonal, and the `30-60-90` and isosceles right instances

NOTE, UNAUDITED.  (Credit: Laczkovich, Beeson-Zhang for the statements instantiated.)
`rectC a b`: the rectangle `Rect a b` as a `CongruentRegionDissection` with 2 tiles (the two diagonal halves; generalises
`L1990Z.sqC`).  `witness_30_60_90`: for `Rect 1 (sqrt 3)` the model `triA 1 sqrt3` has angles `pi/3` at vertex `0`, `pi/2` at vertex `1`;
so `L2B6H.lem38_rect` applies to it (nonvacuity of its hypotheses), and `L2B6H.sides_comb`, `L2B6H.area_rect` are exercised.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990O MeasureTheory

namespace Erdos634.Laczkovich.L2B6M

noncomputable def rectR (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : RegionDissection 2 where
  region := Rect a b
  tile := ![triA a b (mul_pos ha hb).ne', triB a b (mul_pos ha hb).ne']
  covers := by
    rw [rect_eq_union a b ha hb (mul_pos ha hb).ne']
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
    have key : Disjoint (interior (triA a b (mul_pos ha hb).ne').carrier)
        (interior (triB a b (mul_pos ha hb).ne').carrier) := by
      rw [Set.disjoint_iff]
      rintro z ⟨h1, h2⟩
      have hW : IsOpen (interior (triA a b (mul_pos ha hb).ne').carrier ∩
          interior (triB a b (mul_pos ha hb).ne').carrier) := isOpen_interior.inter isOpen_interior
      have hpos := hW.measure_pos volume ⟨z, h1, h2⟩
      have hnull := inter_null a b (mul_pos ha hb).ne'
      have := measure_mono (μ := volume) (show interior (triA a b (mul_pos ha hb).ne').carrier ∩
        interior (triB a b (mul_pos ha hb).ne').carrier ⊆
        (triA a b (mul_pos ha hb).ne').carrier ∩ (triB a b (mul_pos ha hb).ne').carrier from
          Set.inter_subset_inter interior_subset interior_subset)
      rw [hnull] at this
      exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key
    · exact key.symm
    · exact absurd rfl hij

theorem triB_congr_triA (a b : ℝ) (h : a * b ≠ 0) : (triB a b h).Congruent (triA a b h) := by
  let σ : Equiv.Perm (Fin 3) :=
    ⟨![2, 0, 1], ![1, 2, 0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
  refine Erdos634.SssCongruent.congruent_of_dist_perm σ (fun i j => ?_)
  have hd : ∀ x₁ y₁ x₂ y₂ : ℝ, dist (mkPt x₁ y₁) (mkPt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    intro x₁ y₁ x₂ y₂
    rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have s0 : σ 0 = 2 := rfl
  have s1 : σ 1 = 0 := rfl
  have s2 : σ 2 = 1 := rfl
  fin_cases i <;> fin_cases j <;> simp [triA_pts, triB_pts, hd, s0, s1, s2] <;> ring_nf

noncomputable def rectC (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : CongruentRegionDissection 2 where
  toRegionDissection := rectR a b ha hb
  model := triA a b (mul_pos ha hb).ne'
  tiles_congruent := by
    intro i
    fin_cases i
    · exact Erdos634.Geometry.Tri.Congruent.refl _
    · exact triB_congr_triA a b _

theorem rectC_region (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (rectC a b ha hb).region = Rect a b := rfl

end Erdos634.Laczkovich.L2B6M
