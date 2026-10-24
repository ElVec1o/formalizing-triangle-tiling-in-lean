import Mathlib
import Erdos634.Draft.BeesonZ35
import Erdos634.Draft.BeesonRF21A

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemma 3.4: the degree step and the corner arithmetic

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, proof of Lemma 3.4), Beeson-Rosu, Zhang, Laczkovich (DCG 48 (2012), graph `Gamma_c`), Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed proof of Lemma 3.4 (triangle ABC tiled by `(alpha, beta, 2 pi/3)`, noncommensurable angles, ABC not similar to the tile; claim: a c-relation, or (i) every
tile supported by the boundary has its c edge on the boundary and (ii) ABC is equilateral or has angles `(pi/3, 2 alpha, 2 beta)`):
 (1) no `gamma` at a vertex of ABC; (2) if no c-relation, the out-degree of every node of `Gamma_c` is at least one (Lemma 3.1), the in-degree at most one, so by
 the degree sum "every node has both in-degree and out-degree equal to 1", and no link emanates from a vertex of the boundary; (3) hence every boundary tile is
 supported by its c edge (else Lemma 3.1 gives a c-link); (4) each vertex of ABC then meets at least two tiles, "so exactly 6 tiles contributing three each of
 alpha and beta", angles `(2 alpha, 2 beta, alpha+beta)` or `(alpha+beta)^3`.
Here: `outdeg_eq_indeg` and `no_link_from_boundary` (step 2, any finite digraph; uses `BeesonZ35.sum_f_zero`), `corner_counts` (step 1 as a counting statement, which
also removes the gap noted in `BeesonZ61C`: a corner `gamma + alpha` is excluded by the total count, not by the corner alone), `corner_final` (step 4, counts), and
`not_two_c_at_corner` (a tile has at most one c edge at a corner, the "at least two tiles" of step 4).
NOT here (named blocker): that the c-links of a `CongruentDissection` form such a digraph with `out >= 1` at heads (needs Lemma 3.1 on maximal segments, the segment
layer of Definition 2.1) and `in <= 1`; this is carried by hypotheses `hout`, `hin`, `hmix`, `hbd`.  The conclusion of the digraph step is therefore conditional on
those; `graph_step_witness` shows they are jointly satisfiable.
-/

namespace Erdos634.Draft.BeesonRF21

open Erdos634.Draft.BeesonZ35

section graph
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]

/-- With `out >= 1` at every vertex that is the head of a link and `in <= 1` everywhere, out-degree equals in-degree at every vertex. -/
theorem outdeg_eq_indeg (head tail : L → V)
    (hout : ∀ v, 1 ≤ (Finset.univ.filter (fun l => head l = v)).card → 1 ≤ (Finset.univ.filter (fun l => tail l = v)).card)
    (hin : ∀ v, (Finset.univ.filter (fun l => head l = v)).card ≤ 1) (v : V) :
    (Finset.univ.filter (fun l => tail l = v)).card = (Finset.univ.filter (fun l => head l = v)).card := by
  have h0 := sum_f_zero head tail
  have hnn : ∀ w, 0 ≤ f head tail w := by
    intro w
    unfold f
    have h1 := hin w
    by_cases h : 1 ≤ (Finset.univ.filter (fun l => head l = w)).card
    · have := hout w h; omega
    · omega
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hnn w)).mp h0 v (Finset.mem_univ _)
  unfold f at hz
  omega

/-- **Degree step of Lemma 3.4.**  A vertex that is the head of no link has no link emanating from it; in particular for boundary vertices. -/
theorem no_link_from_boundary (head tail : L → V) (bdry : V → Prop)
    (hout : ∀ v, 1 ≤ (Finset.univ.filter (fun l => head l = v)).card → 1 ≤ (Finset.univ.filter (fun l => tail l = v)).card)
    (hin : ∀ v, (Finset.univ.filter (fun l => head l = v)).card ≤ 1)
    (hbd : ∀ v, bdry v → (Finset.univ.filter (fun l => head l = v)).card = 0) (v : V) (hv : bdry v) :
    (Finset.univ.filter (fun l => tail l = v)).card = 0 := by
  have := outdeg_eq_indeg head tail hout hin v
  rw [hbd v hv] at this; exact this

/-- **Step (3).**  If every boundary vertex where a c-edge meets a non-c edge (`mix`) must have a link emanating (Lemma 3.1 plus the no-relation assumption), then no
boundary vertex is `mix`. -/
theorem no_mixed_boundary (head tail : L → V) (bdry mix : V → Prop)
    (hout : ∀ v, 1 ≤ (Finset.univ.filter (fun l => head l = v)).card → 1 ≤ (Finset.univ.filter (fun l => tail l = v)).card)
    (hin : ∀ v, (Finset.univ.filter (fun l => head l = v)).card ≤ 1)
    (hbd : ∀ v, bdry v → (Finset.univ.filter (fun l => head l = v)).card = 0)
    (hmix : ∀ v, bdry v → mix v → 1 ≤ (Finset.univ.filter (fun l => tail l = v)).card) (v : V) (hv : bdry v) : ¬ mix v := by
  intro hm
  have := hmix v hv hm
  have h2 := no_link_from_boundary head tail bdry hout hin hbd v hv
  omega

end graph

/-- the hypotheses of the digraph step are jointly satisfiable with a boundary vertex present: vertices `0` (boundary, no link), `1`, `2` (a 2-cycle of links). -/
theorem graph_step_witness : ∃ (head tail : Bool → Fin 3), ∃ bdry mix : Fin 3 → Prop,
    (∀ v, 1 ≤ (Finset.univ.filter (fun l => head l = v)).card → 1 ≤ (Finset.univ.filter (fun l => tail l = v)).card) ∧
    (∀ v, (Finset.univ.filter (fun l => head l = v)).card ≤ 1) ∧
    (∀ v, bdry v → (Finset.univ.filter (fun l => head l = v)).card = 0) ∧
    (∀ v, bdry v → mix v → 1 ≤ (Finset.univ.filter (fun l => tail l = v)).card) ∧ (∃ v, bdry v) := by
  classical
  refine ⟨fun l => if l then 1 else 2, fun l => if l then 2 else 1, fun v => v = 0, fun v => False, ?_, ?_, ?_, ?_, ⟨0, rfl⟩⟩
  · decide
  · decide
  · decide
  · decide

/-- a tile has at most one `c` edge at a corner: two boundary `c` edges at a vertex of ABC come from two different tiles ("at least two tiles"). -/
theorem not_two_c_at_corner (u : FanTile) : ¬ (u.left = .c ∧ u.right = .c) := by
  intro ⟨h1, h2⟩
  have := c_per_tile u
  simp [ind, h1, h2] at this
  split_ifs at this <;> omega

/-- **Corner counts (step 1).**  Let `gamma = 2 pi/3`, `beta = pi/3 - alpha`, `alpha` not a rational multiple of `pi`; if the three corner angles of a triangle
are `x_c alpha + y_c beta + z_c gamma` summing to `pi`, each corner meeting at least one tile, then either each corner has exactly one tile and there is exactly one
`gamma`, `alpha`, `beta` in all (the triangle is similar to the tile), or there is no `gamma` and three `alpha`, three `beta`. -/
theorem corner_counts (α β γ : ℝ) (hγ : γ = 2 * Real.pi / 3) (hβ : β = Real.pi / 3 - α)
    (hirr : ∀ r : ℚ, α ≠ (r : ℝ) * Real.pi) (x y z : Fin 3 → ℕ)
    (hsum : ∑ c, ((x c : ℝ) * α + y c * β + z c * γ) = Real.pi) (hpos : ∀ c, 1 ≤ x c + y c + z c) :
    ((∑ c, z c) = 1 ∧ (∑ c, x c) = 1 ∧ (∑ c, y c) = 1 ∧ ∀ c, x c + y c + z c = 1) ∨
      ((∑ c, z c) = 0 ∧ (∑ c, x c) = 3 ∧ (∑ c, y c) = 3) := by
  have hpi := Real.pi_pos
  have hs : (∑ c, (x c : ℝ)) * α + (∑ c, (y c : ℝ)) * β + (∑ c, (z c : ℝ)) * γ = Real.pi := by
    rw [← hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  set X : ℕ := ∑ c, x c with hX
  set Y : ℕ := ∑ c, y c with hY
  set Z : ℕ := ∑ c, z c with hZ
  have hs' : (X : ℝ) * α + Y * β + Z * γ = Real.pi := by simpa [hX, hY, hZ] using hs
  have hXY : X = Y := by
    by_contra hne
    have hne' : (X : ℝ) - Y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    apply hirr (((1 : ℚ) - Y / 3 - 2 * Z / 3) / ((X : ℚ) - Y))
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hne']
    rw [hβ, hγ] at hs'
    linarith
  rw [← hXY] at hs'
  have h2 : ((X : ℝ) + 2 * Z) * Real.pi = 3 * Real.pi := by
    rw [hβ, hγ] at hs'; linarith
  have h3 : (X : ℝ) + 2 * Z = 3 := by
    have := mul_right_cancel₀ hpi.ne' h2; exact this
  have h4 : X + 2 * Z = 3 := by exact_mod_cast h3
  have hp := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2
  have e1 : X = x 0 + x 1 + x 2 := Fin.sum_univ_three x
  have e2 : Y = y 0 + y 1 + y 2 := Fin.sum_univ_three y
  have e3 : Z = z 0 + z 1 + z 2 := Fin.sum_univ_three z
  have hXY' : X = Y := hXY
  by_cases hz : Z = 0
  · right; refine ⟨hz, ?_, ?_⟩ <;> omega
  · left
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro c
    fin_cases c <;> simp <;> omega

/-- **Corner arithmetic (step 4).**  With three `alpha`, three `beta` and at least two tiles at each corner, every corner has exactly two tiles, and the corner
types are `(1,1),(1,1),(1,1)` or `(2,0),(0,2),(1,1)` in some order. -/
theorem corner_final (x y : Fin 3 → ℕ) (hx : ∑ c, x c = 3) (hy : ∑ c, y c = 3) (h2 : ∀ c, 2 ≤ x c + y c) :
    (∀ c, x c = 1 ∧ y c = 1) ∨ ∃ c d e : Fin 3, c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ x c = 2 ∧ y c = 0 ∧ x d = 0 ∧ y d = 2 ∧ x e = 1 ∧ y e = 1 := by
  rw [Fin.sum_univ_three] at hx hy
  have a0 := h2 0; have a1 := h2 1; have a2 := h2 2
  have b0 : x 0 ≤ 2 := by omega
  have b1 : x 1 ≤ 2 := by omega
  have b2 : x 2 ≤ 2 := by omega
  have c0 : y 0 = 2 - x 0 := by omega
  have c1 : y 1 = 2 - x 1 := by omega
  have c2 : y 2 = 2 - x 2 := by omega
  rcases (show x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 by omega) with h | h | h <;>
  rcases (show x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 by omega) with h' | h' | h' <;>
  first
  | (exfalso; omega)
  | (left; intro c; fin_cases c <;> simp <;> omega)
  | exact Or.inr ⟨0, 1, 2, by decide, by decide, by decide, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | exact Or.inr ⟨0, 2, 1, by decide, by decide, by decide, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | exact Or.inr ⟨1, 0, 2, by decide, by decide, by decide, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | exact Or.inr ⟨1, 2, 0, by decide, by decide, by decide, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | exact Or.inr ⟨2, 0, 1, by decide, by decide, by decide, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | exact Or.inr ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega, by omega, by omega, by omega, by omega⟩

#print axioms outdeg_eq_indeg
#print axioms no_mixed_boundary
#print axioms graph_step_witness
#print axioms not_two_c_at_corner
#print axioms corner_counts
#print axioms corner_final

end Erdos634.Draft.BeesonRF21
