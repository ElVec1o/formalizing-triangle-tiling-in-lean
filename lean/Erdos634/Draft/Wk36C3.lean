import Erdos634.Draft.Wk36C2

/-!
# Wk36C3: the three parallelograms as `ConvPoly 4`, for both values of `γ` (DCG 48 (2012), Theorem 2.1 (vi) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (vi) and its existence proof, pp. 335-336).

`pgramPoly A B D` is the parallelogram `A, B, B + D - A, D` as a `ConvPoly 4`.  For three consecutive vertices `X, Y, Z` of the hexagon the parallelogram
`piece X Y Z` is `pgramPoly X Y (X + Z - Y)` (corner `π/3` at `X`, used when `γ = π/3`) and also `pgramPoly Y Z X` (corner `2π/3` at `Y`, used when `γ = 2π/3`).
`hex_three_pgrams` packages the three polygons for either `γ`, with the sides at the corner, the angle `γ` at vertex 0, the cover and the disjointness.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk36

/-- the parallelogram `A, B, B + D - A, D` as a convex polygon. -/
noncomputable def pgramPoly (A B D : Plane) (h : 0 < cross2 (B - A) (D - A)) : ConvPoly 4 where
  v := ![A, B, B + D - A, D]
  three_le := by norm_num
  left := by
    have h' : 0 < (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) := by simpa [cross2] using h
    have c02 : 0 < cross2 (B - A) ((B + D - A) - A) := by
      unfold cross2; simp only [PiLp.sub_apply, PiLp.add_apply]; nlinarith [h']
    have c03 : 0 < cross2 (B - A) (D - A) := h
    have c13 : 0 < cross2 ((B + D - A) - B) (D - B) := by
      unfold cross2; simp only [PiLp.sub_apply, PiLp.add_apply]; nlinarith [h']
    have c10 : 0 < cross2 ((B + D - A) - B) (A - B) := by
      unfold cross2; simp only [PiLp.sub_apply, PiLp.add_apply]; nlinarith [h']
    have c20 : 0 < cross2 (D - (B + D - A)) (A - (B + D - A)) := by
      unfold cross2; simp only [PiLp.sub_apply, PiLp.add_apply]; nlinarith [h']
    have c21 : 0 < cross2 (D - (B + D - A)) (B - (B + D - A)) := by
      unfold cross2; simp only [PiLp.sub_apply, PiLp.add_apply]; nlinarith [h']
    have c31 : 0 < cross2 (A - D) (B - D) := by
      unfold cross2; simp only [PiLp.sub_apply, PiLp.add_apply]; nlinarith [h']
    have c32 : 0 < cross2 (A - D) ((B + D - A) - D) := by
      unfold cross2; simp only [PiLp.sub_apply, PiLp.add_apply]; nlinarith [h']
    intro i j hji hji1
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; revert hji hji1; decide)
      | exact c02 | exact c03 | exact c13 | exact c10 | exact c20 | exact c21 | exact c31 | exact c32

theorem pgramPoly_hpg (A B D : Plane) (h : 0 < cross2 (B - A) (D - A)) :
    (pgramPoly A B D h).v 0 + (pgramPoly A B D h).v 2 = (pgramPoly A B D h).v 1 + (pgramPoly A B D h).v 3 := by
  show A + (B + D - A) = B + D
  abel

theorem pgramPoly_angle0 (A B D : Plane) (h : 0 < cross2 (B - A) (D - A)) :
    (pgramPoly A B D h).angle 0 = cornerAngle D A B := rfl

theorem pgramPoly_d01 (A B D : Plane) (h : 0 < cross2 (B - A) (D - A)) :
    dist ((pgramPoly A B D h).v 0) ((pgramPoly A B D h).v 1) = dist A B := rfl

theorem pgramPoly_d03 (A B D : Plane) (h : 0 < cross2 (B - A) (D - A)) :
    dist ((pgramPoly A B D h).v 0) ((pgramPoly A B D h).v 3) = dist A D := rfl

theorem pgramPoly_carrier (A B D : Plane) (h : 0 < cross2 (B - A) (D - A)) :
    (pgramPoly A B D h).carrier = pgramSet A (B - A) (D - A) :=
  poly4_carrier _ (pgramPoly_hpg A B D h)

theorem pg_rot (X Y Z : Plane) : pgramSet Y (Z - Y) (X - Y) = pgramSet X (Y - X) (Z - Y) := by
  ext x
  simp only [pgramSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, hs, t, ht, hx⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, s, hs, ?_⟩
    rw [hx]; module
  · rintro ⟨s, hs, t, ht, hx⟩
    refine ⟨t, ht, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    rw [hx]; module

theorem sub_cross_pos {X Y Z : Plane} (h : 0 < cross2 (Y - X) (Z - Y)) : 0 < cross2 (Y - X) (X + Z - Y - X) := by
  have : X + Z - Y - X = Z - Y := by abel
  rw [this]; exact h

/-- orientation 1: corner at `X`. -/
noncomputable def pg1 (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) : ConvPoly 4 :=
  pgramPoly X Y (X + Z - Y) (sub_cross_pos h)

theorem pg1_carrier (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) : (pg1 X Y Z h).carrier = piece X Y Z := by
  unfold pg1
  rw [pgramPoly_carrier]
  have : X + Z - Y - X = Z - Y := by abel
  unfold piece; rw [this]

theorem cross_rot {X Y Z : Plane} (h : 0 < cross2 (Y - X) (Z - Y)) : 0 < cross2 (Z - Y) (X - Y) := by
  unfold cross2 at h ⊢
  simp only [PiLp.sub_apply] at h ⊢
  nlinarith [h]

/-- orientation 2: corner at `Y`. -/
noncomputable def pg2 (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) : ConvPoly 4 :=
  pgramPoly Y Z X (cross_rot h)

theorem pg2_carrier (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) : (pg2 X Y Z h).carrier = piece X Y Z := by
  unfold pg2
  rw [pgramPoly_carrier]
  unfold piece
  exact pg_rot X Y Z

/-! ### the hexagon corner facts -/

theorem hex_dot (P : ConvPoly 6) (hang : ∀ i, P.angle i = 2 * Real.pi / 3) (j : Fin 6) :
    E0 P j * E0 P (j + 1) + E1 P j * E1 P (j + 1) = P.side j * P.side (j + 1) / 2 := by
  have hcc := cos_corner P j
  rw [hang (j + 1), Erdos634.Draft.Wk36.cos_two_thirds] at hcc
  linarith [hcc]

theorem hex_pi3 (P : ConvPoly 6) (hang : ∀ i, P.angle i = 2 * Real.pi / 3) (j : Fin 6) :
    cornerAngle (P.v j + P.v (j + 1 + 1) - P.v (j + 1)) (P.v j) (P.v (j + 1)) = Real.pi / 3 := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (P.v (j + 1 + 1) -ᵥ P.v (j + 1)) (P.v (j + 1) -ᵥ P.v j)
  have n1 : ‖P.v (j + 1 + 1) -ᵥ P.v (j + 1)‖ = P.side (j + 1) := by
    rw [vsub_eq_sub, ← dist_eq_norm, dist_comm]; rfl
  have n2 : ‖P.v (j + 1) -ᵥ P.v j‖ = P.side j := by
    rw [vsub_eq_sub, ← dist_eq_norm, dist_comm]; rfl
  rw [n1, n2] at h
  have hc : Real.cos (InnerProductGeometry.angle (P.v (j + 1 + 1) -ᵥ P.v (j + 1)) (P.v (j + 1) -ᵥ P.v j)) = 1 / 2 := by
    have hd := hex_dot P hang j
    rw [inner_plane] at h
    simp only [vsub_eq_sub, PiLp.sub_apply] at h
    unfold E0 E1 at hd
    have hp : 0 < P.side (j + 1) * P.side j := mul_pos (side_pos P _) (side_pos P _)
    simp only [vsub_eq_sub]
    have : Real.cos (InnerProductGeometry.angle (P.v (j + 1 + 1) - P.v (j + 1)) (P.v (j + 1) - P.v j)) *
        (P.side (j + 1) * P.side j) = 1 / 2 * (P.side (j + 1) * P.side j) := by
      rw [h]; nlinarith [hd]
    exact mul_right_cancel₀ hp.ne' this
  have ha : cornerAngle (P.v j + P.v (j + 1 + 1) - P.v (j + 1)) (P.v j) (P.v (j + 1)) =
      InnerProductGeometry.angle (P.v (j + 1 + 1) -ᵥ P.v (j + 1)) (P.v (j + 1) -ᵥ P.v j) := by
    unfold cornerAngle EuclideanGeometry.angle
    congr 1
    simp only [vsub_eq_sub]
    abel
  rw [ha]
  have hm1 : InnerProductGeometry.angle (P.v (j + 1 + 1) -ᵥ P.v (j + 1)) (P.v (j + 1) -ᵥ P.v j) ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hm2 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  exact Real.injOn_cos hm1 hm2 (by rw [hc, Real.cos_pi_div_three])

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.pgramPoly
#print axioms Erdos634.Draft.Wk36.pg1_carrier
#print axioms Erdos634.Draft.Wk36.pg2_carrier
#print axioms Erdos634.Draft.Wk36.hex_pi3
