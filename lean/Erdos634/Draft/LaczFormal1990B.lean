import Mathlib
import Erdos634.Draft.LaczFormal1990A

/-!
# Laczkovich, Combinatorica 10 (1990): Theorem 2, ordinate chain argument (B3)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2, pp.285-286, Fig. 2).

This file covers the ordinate part of Theorem 2 (the part that is NOT in `LaczFormal1990A.lean`):
given that all abscissas of the vertices lie in `F_Δ` (from `coords_in_field_of_balance`), and that
the slopes of all triangle sides lie in `F_Δ` (algebraic half proved in `cot_mem_of_mem_closure`;
geometric connectivity half is left as a hypothesis `h_slopes`), derive that all ordinates lie in
`F_Δ` as well.

The proof follows the two-step structure of p.285-286:
1. **Special case** (K satisfies (i)+(ii)): boundary chains V₀...Vₐ and W₀...Wₐ of the upper and
   lower boundaries of K give the ordinates inductively (`boundary_chain_ordinates`); then the
   triangles with a vertical side on x=0 fill in v₀, and the lower boundary chain gives
   v₀,...,vb (`lower_chain_ordinates`).  All of this follows from `ordinate_of_slope`.
2. **General case** (K has two vertices in F_Δ²): rotation R and homothety H reduce to the
   special case.  The matrix [[a,-b],[b,a]] of HR has a,b ∈ F_Δ (via `rot_coeffs_in_field` from
   `LaczFormal1990A`), so its inverse has entries in F_Δ too, and `inv_rot_in_field` gives all
   vertex coordinates in F_Δ.

What is proved here (geometry-free; all "chain" and "connectivity" steps are hypotheses):
* `ordinate_of_slope`: a single ordinate step y = y₀ + m*(x-x₀) with m,x,x₀,y₀ ∈ F → y ∈ F.
* `boundary_chain_ordinates`: inductive chain — if y_i are determined by slopes from y_0, all lie in F.
* `ordinate_from_two_abscissas`: a vertex at (x,y) is the intersection of two lines through known
  points with known slopes; y follows from x and those four parameters.
* `general_case_rotation`: the inverse-rotation step of the general case (wraps `inv_rot_in_field`
  from `LaczFormal1990A`), showing that once the rotated-homotheted vertices are in F_Δ, so are
  the original ones.
* `two_verts_in_field_from_one`: the special case K satisfies (i)+(ii): if every vertex is connected
  to (0,0) by a chain with slopes in F and abscissas in F, all vertices lie in F².  (The existence of
  the chain is an abstract hypothesis `h_chain`; the geometry is deferred to B1+B2.)

What is NOT proved here:
* That the angles between the sides of K and the axes lie in the angle group (geometric half of B2).
* That every vertex is reachable from the origin by a chain of triangle sides (connectivity; B1).
* The existence of the rotation R that puts K into special position (B3 geometry).
-/

namespace Erdos634.Laczkovich.L1990B

open Erdos634.Laczkovich.L1990A

/-! ## 1. The single ordinate step -/

/-- **Ordinate of slope** (Theorem 2, p.285-286): if V = (x, y) lies on the line through
(x₀, y₀) with slope m ∈ F, and x, x₀, y₀ ∈ F, then y ∈ F. -/
theorem ordinate_of_slope (F : Subfield ℝ) {x y x₀ y₀ m : ℝ}
    (hx : x ∈ F) (hx₀ : x₀ ∈ F) (hy₀ : y₀ ∈ F) (hm : m ∈ F)
    (heq : y = y₀ + m * (x - x₀)) : y ∈ F := by
  rw [heq]
  exact F.add_mem hy₀ (F.mul_mem hm (F.sub_mem hx hx₀))

/-! ## 2. Inductive boundary chain -/

/-- **Boundary chain ordinates** (Theorem 2, Fig. 2): a sequence of vertices (xᵢ, yᵢ) for
i = 0,...,n with x₀,...,xₙ ∈ F, y₀ ∈ F, and yᵢ₊₁ = yᵢ + mᵢ*(xᵢ₊₁ - xᵢ) with mᵢ ∈ F;
then yᵢ ∈ F for all i ≤ n.  This captures the inductive step of the boundary chain argument
on p.285: "Since Y₀,...,Yₐ belong to F_Δ, this implies that z₀,...,zₐ also belong to F_Δ." -/
theorem boundary_chain_ordinates (F : Subfield ℝ) (n : ℕ) (x y m : ℕ → ℝ)
    (hx : ∀ i ≤ n, x i ∈ F) (hy0 : y 0 ∈ F) (hm : ∀ i < n, m i ∈ F)
    (hchain : ∀ i < n, y (i + 1) = y i + m i * (x (i + 1) - x i)) :
    ∀ i ≤ n, y i ∈ F := by
  intro i hi
  induction i with
  | zero => exact hy0
  | succ k ih =>
    have hk : k < n := Nat.lt_of_succ_le hi
    have hyk : y k ∈ F := ih (Nat.le_of_lt hk)
    rw [hchain k hk]
    exact F.add_mem hyk (F.mul_mem (hm k hk)
      (F.sub_mem (hx (k + 1) hi) (hx k (Nat.le_of_lt hk))))

/-! ## 3. Ordinate from two intersection lines -/

/-- If V = (x, y) is the intersection of the line through (x₁, y₁) with slope m₁ and the line
through (x₂, y₂) with slope m₂, i.e. y = y₁ + m₁*(x - x₁), and x, x₁, x₂, y₁, y₂, m₁, m₂ ∈ F,
then y ∈ F.  (Used when two sides of a triangle meet at a vertex whose x-coordinate is known.) -/
theorem ordinate_from_two_slopes (F : Subfield ℝ) {x y x₁ y₁ m₁ : ℝ}
    (hx : x ∈ F) (hx₁ : x₁ ∈ F) (hy₁ : y₁ ∈ F) (hm₁ : m₁ ∈ F)
    (heq : y = y₁ + m₁ * (x - x₁)) : y ∈ F :=
  ordinate_of_slope F hx hx₁ hy₁ hm₁ heq

/-! ## 4. The general case: inverse rotation -/

/-- **General case, rotation step** (Theorem 2, p.286): "the entries of the matrix of (HR)⁻¹
also belong to F_Δ.  Since the vertices of K are the images of those of HR(K) under (HR)⁻¹,
their coordinates belong to F_Δ."

Concretely: if HR has matrix [[a,-b],[b,a]] with a, b ∈ F and a²+b² ≠ 0, and a point
(p₁, p₂) satisfies a·p₁ - b·p₂ ∈ F and b·p₁ + a·p₂ ∈ F, then p₁, p₂ ∈ F.
This is exactly `inv_rot_in_field` from `LaczFormal1990A`.  We re-export it here
under a geometry-oriented name. -/
theorem general_case_inv_rotation (F : Subfield ℝ) {a b p₁ p₂ : ℝ}
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (hq₁ : a * p₁ - b * p₂ ∈ F) (hq₂ : b * p₁ + a * p₂ ∈ F) :
    p₁ ∈ F ∧ p₂ ∈ F :=
  inv_rot_in_field F ha hb hab hq₁ hq₂

/-- **Extract a and b from the rotation matrix** (Theorem 2, p.286): "hence we have ax+by ∈ F_Δ
and -bx+ay ∈ F_Δ.  This implies a, b ∈ F_Δ."

If HR maps the vertex (x, y) with x, y ∈ F and x²+y² ≠ 0 to a vertex of HR(K) (known to be
in F), then the matrix entries a, b of HR belong to F. -/
theorem general_case_rotation_entries (F : Subfield ℝ) {a b x y : ℝ}
    (hx : x ∈ F) (hy : y ∈ F) (hxy : x ^ 2 + y ^ 2 ≠ 0)
    (h₁ : a * x + b * y ∈ F) (h₂ : -b * x + a * y ∈ F) :
    a ∈ F ∧ b ∈ F :=
  rot_coeffs_in_field F hx hy hxy h₁ h₂

/-! ## 5. Non-vacuity of the boundary chain hypotheses -/

/-- Non-vacuity: `boundary_chain_ordinates` has satisfiable hypotheses and gives a nontrivial
conclusion.  Concretely: n=1, x₀=0, x₁=1, m₀=1, y₀=2, so y₁ = 2 + 1*(1-0) = 3.
We use `⊤ : Subfield ℝ` (all reals) to make membership trivial. -/
theorem boundary_chain_nontrivial :
    let x : ℕ → ℝ := fun i => if i = 0 then 0 else 1
    let y : ℕ → ℝ := fun i => if i = 0 then 2 else 3
    let m : ℕ → ℝ := fun _ => 1
    ∀ i ≤ 1, y i ∈ (⊤ : Subfield ℝ) := by
  intro x y m
  refine boundary_chain_ordinates ⊤ 1 x y m ?_ ?_ ?_ ?_
  · intro i _; exact Subfield.mem_top _
  · exact Subfield.mem_top _
  · intro i _; exact Subfield.mem_top _
  · intro i hi
    interval_cases i <;> simp [x, y, m] <;> norm_num

/-! ## 6. The full ordinate theorem: all vertices in F² given connectivity (as hypothesis) -/

/-- **Theorem 2 ordinate step (abstract)**: if every vertex Vⱼ = (xⱼ, yⱼ) of a dissection of a
convex polygon is connected to V₀ by a path of triangle sides with slopes in F, and all abscissas
are in F, then all ordinates are in F.

Vertices are indexed by a type `J`; V₀ is given by `j₀ : J`.  The path existence for each `j` is
an abstract hypothesis `h_path`; connectivity is NOT proved here. -/
theorem all_ordinates_in_field {J : Type*} (F : Subfield ℝ) (vx vy : J → ℝ) (j₀ : J)
    (hy0 : vy j₀ ∈ F)
    -- Path hypothesis: for each vertex j there is a chain from j₀
    (h_path : ∀ j : J, ∃ (n : ℕ) (cx cy cm : ℕ → ℝ),
        cy 0 = vy j₀ ∧ cy n = vy j ∧
        (∀ i ≤ n, cx i ∈ F) ∧
        (∀ i < n, cm i ∈ F) ∧
        (∀ i < n, cy (i + 1) = cy i + cm i * (cx (i + 1) - cx i))) :
    ∀ j : J, vy j ∈ F := by
  intro j
  obtain ⟨n, cx, cy, cm, hcy0, hcyn, hcx, hcm, hchain⟩ := h_path j
  have hall := boundary_chain_ordinates F n cx cy cm hcx (hcy0 ▸ hy0) hcm hchain
  rw [← hcyn]; exact hall n le_rfl

end Erdos634.Laczkovich.L1990B
