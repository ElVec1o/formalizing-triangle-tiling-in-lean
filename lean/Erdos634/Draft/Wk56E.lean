import Erdos634.Draft.Wk56D

/-!
# Wk56E: DCG 19 Theorem 2, `n = 3`: assembly (`thm2_n3`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425.  The three pieces `Z1, Z2, Z3` of `Wk56D` cover `regPoly 3 ρ`
(three sectors from the centre), have pairwise disjoint interiors (separating lines through the centre) and are `SimTrap (s/3) (4s/3) 1`.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace Pointwise

theorem Z_simtrap (ρ : ℝ) (hρ : 0 < ρ) :
    SimTrap (Real.sqrt 3 / 3) (4 * Real.sqrt 3 / 3) 1 (Z1 ρ) ∧ SimTrap (Real.sqrt 3 / 3) (4 * Real.sqrt 3 / 3) 1 (Z2 ρ) ∧
      SimTrap (Real.sqrt 3 / 3) (4 * Real.sqrt 3 / 3) 1 (Z3 ρ) := by
  obtain ⟨f1, f2, f3⟩ := frame2_ok
  obtain ⟨g1, g2, g3⟩ := frame3_ok
  have hu : ‖pt 0 1‖ = 1 := by apply norm_pt_eq_one; norm_num
  have hv : ‖pt (-1) 0‖ = 1 := by apply norm_pt_eq_one; norm_num
  have huv : ⟪pt 0 1, pt (-1) 0⟫ = 0 := by rw [inner_eq]; simp
  have hu2 : ‖pt (-(Real.sqrt 3 / 2)) (-(1 / 2))‖ = 1 := f1
  exact ⟨⟨_, _, _, ρ, hρ, hu, hv, huv, rfl⟩, ⟨_, _, _, ρ, hρ, f1, f2, f3, rfl⟩, ⟨_, _, _, ρ, hρ, g1, g2, g3, rfl⟩⟩

theorem thm2_n3 : Thm2Stmt 3 := by
  intro ρ hρ
  have hs := sq3
  have hp := sq3_pos
  obtain ⟨s1, s2, s3⟩ := Z_simtrap ρ hρ
  have hm1 : (pt 1 (-Real.sqrt 3) : Plane) ≠ 0 := by
    intro h; have := congrArg (fun w : Plane => w 0) h; simp at this
  have hm2 : (pt 1 (Real.sqrt 3) : Plane) ≠ 0 := by
    intro h; have := congrArg (fun w : Plane => w 0) h; simp at this
  have hm3 : (pt 1 0 : Plane) ≠ 0 := by
    intro h; have := congrArg (fun w : Plane => w 0) h; simp at this
  have d12 : Disjoint (interior (Z1 ρ)) (interior (Z2 ρ)) := by
    refine (disjoint_interior_of_halfplanes (m := pt 1 (-Real.sqrt 3)) hm1 (r := 0) ?_ ?_).symm
    · intro z hz
      have := (Z2_iff ρ hρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.1]
    · intro z hz
      have := (Z1_iff ρ hρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.2.2.2]
  have d23 : Disjoint (interior (Z2 ρ)) (interior (Z3 ρ)) := by
    refine (disjoint_interior_of_halfplanes (m := pt 1 (Real.sqrt 3)) hm2 (r := 0) ?_ ?_).symm
    · intro z hz
      have := (Z3_iff ρ hρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.2.1]
    · intro z hz
      have := (Z2_iff ρ hρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.2.2.2]
  have d31 : Disjoint (interior (Z3 ρ)) (interior (Z1 ρ)) := by
    refine (disjoint_interior_of_halfplanes (m := pt 1 0) hm3 (r := 0) ?_ ?_)
    · intro z hz
      have := (Z3_iff ρ hρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.1]
    · intro z hz
      have := (Z1_iff ρ hρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.1]
  have hU : (⋃ i, (![Z1 ρ, Z2 ρ, Z3 ρ] : Fin 3 → Set Plane) i) = regPoly 3 ρ := by
    ext z
    rw [Set.mem_iUnion, regPoly3_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · have h : z ∈ Z1 ρ := hi
        obtain ⟨a, b, c, d⟩ := (Z1_iff ρ hρ z).mp h
        refine ⟨b, ?_, c⟩; linarith
      · have h : z ∈ Z2 ρ := hi
        obtain ⟨a, b, c, d⟩ := (Z2_iff ρ hρ z).mp h
        exact ⟨c, b, by linarith⟩
      · have h : z ∈ Z3 ρ := hi
        obtain ⟨a, b, c, d⟩ := (Z3_iff ρ hρ z).mp h
        exact ⟨by linarith, d, c⟩
    · rintro ⟨a, b, c⟩
      rcases le_or_gt 0 (z 0) with hx | hx
      · rcases le_or_gt (Real.sqrt 3 * z 1) (z 0) with hy | hy
        · exact ⟨0, (Z1_iff ρ hρ z).mpr ⟨hx, a, c, hy⟩⟩
        · exact ⟨1, (Z2_iff ρ hρ z).mpr ⟨hy.le, b, a, by linarith⟩⟩
      · rcases le_or_gt 0 (z 0 + Real.sqrt 3 * z 1) with hy | hy
        · exact ⟨1, (Z2_iff ρ hρ z).mpr ⟨by linarith, b, a, hy⟩⟩
        · exact ⟨2, (Z3_iff ρ hρ z).mpr ⟨hx.le, by linarith, c, b⟩⟩
  refine SimTrapDec_of_fin (P := ![Z1 ρ, Z2 ρ, Z3 ρ]) (c := Real.sqrt 3 / 3) (b := 4 * Real.sqrt 3 / 3) (h := 1)
    one_pos (by positivity) (by nlinarith) ?_ hU ?_
  · intro i; fin_cases i
    · exact s1
    · exact s2
    · exact s3
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact d12
    · exact d31.symm
    · exact d12.symm
    · exact absurd rfl hij
    · exact d23
    · exact d31
    · exact d23.symm
    · exact absurd rfl hij

end Erdos634.Draft.Wk56
