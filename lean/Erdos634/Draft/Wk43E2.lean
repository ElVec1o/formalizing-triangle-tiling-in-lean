import Erdos634.Draft.Wk43E1

/-!
# Wk43E2: every point of an integer half-plane region lies in a unit cell inside it (DCG 48 (2012), Theorem 2.1 (viii) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 336: "A can be decomposed into congruent regular triangles").

`cover_R`: for integer data `(a_j, b_j, c_j)` with `(a_j, b_j) in D6`, the region `R = {(p,q) | c_j <= a_j q - b_j p for all j}`, a box `|p|, |q| <= B` containing `R`
and a strict point of `R`: every point of `R` lies in a cell (up or down, integer corner `(a0, b0)` in the box) all of whose vertices lie in `R` (`OK`).
Proof: strict points by the floor cell (`Wk43E1.floor_cell`, `strict_form`); the cell union is closed (finite); `R` is in the closure of its strict points (segment to a strict point).
-/

open Erdos634.Geometry Erdos634.CertCoord Filter Topology

namespace Erdos634.Draft.Wk43

section cover
variable {ι : Type*} [Fintype ι]

/-- the cell `(t, a0, b0)` has all three vertices in the integer region. -/
def OK (a b c : ι → ℤ) (cell : Bool × ℤ × ℤ) : Prop :=
  ∀ j k, c j ≤ a j * (cvert cell.1 cell.2.1 cell.2.2 k).2 - b j * (cvert cell.1 cell.2.1 cell.2.2 k).1

def InR (a b c : ι → ℤ) (p q : ℝ) : Prop := ∀ j, (c j : ℝ) ≤ (a j : ℝ) * q - (b j : ℝ) * p

open Classical in
/-- the finite set of cells of the box that lie in the region. -/
noncomputable def cellsIn (a b c : ι → ℤ) (B : ℕ) : Finset (Bool × ℤ × ℤ) :=
  ((Finset.univ : Finset Bool) ×ˢ (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B)).filter (OK a b c)

theorem mem_cellsIn {a b c : ι → ℤ} {B : ℕ} {cell : Bool × ℤ × ℤ} :
    cell ∈ cellsIn a b c B ↔ (-(B : ℤ) ≤ cell.2.1 ∧ cell.2.1 ≤ B ∧ -(B : ℤ) ≤ cell.2.2 ∧ cell.2.2 ≤ B) ∧ OK a b c cell := by
  unfold cellsIn
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  tauto

theorem cellIneq_closed (t : Bool) (a0 b0 : ℤ) : IsClosed {z : ℝ × ℝ | cellIneq t a0 b0 z.1 z.2} := by
  cases t <;> simp only [cellIneq, Set.setOf_and] <;>
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_) <;> exact isClosed_le (by fun_prop) (by fun_prop)

theorem strict_cell (a b c : ι → ℤ) (hD : ∀ j, (a j, b j) ∈ D6) (B : ℕ)
    (hB : ∀ p q : ℝ, InR a b c p q → |p| ≤ B ∧ |q| ≤ B) (p q : ℝ)
    (hs : ∀ j, (c j : ℝ) < (a j : ℝ) * q - (b j : ℝ) * p) :
    ∃ cell ∈ cellsIn a b c B, cellIneq cell.1 cell.2.1 cell.2.2 p q := by
  have hR : InR a b c p q := fun j => (hs j).le
  obtain ⟨hp, hq⟩ := hB p q hR
  obtain ⟨t, ht⟩ := floor_cell p q
  refine ⟨(t, ⌊p⌋, ⌊q⌋), ?_, ht⟩
  rw [mem_cellsIn]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun j k => strict_form (a j) (b j) (c j) (hD j) t ⌊p⌋ ⌊q⌋ p q ht (hs j) k⟩
  · exact Int.le_floor.mpr (by have := (abs_le.mp hp).1; push_cast; linarith)
  · have h1 : (⌊p⌋ : ℝ) ≤ B := le_trans (Int.floor_le p) (abs_le.mp hp).2
    exact_mod_cast h1
  · exact Int.le_floor.mpr (by have := (abs_le.mp hq).1; push_cast; linarith)
  · have h1 : (⌊q⌋ : ℝ) ≤ B := le_trans (Int.floor_le q) (abs_le.mp hq).2
    exact_mod_cast h1

theorem cover_R (a b c : ι → ℤ) (hD : ∀ j, (a j, b j) ∈ D6) (B : ℕ)
    (hB : ∀ p q : ℝ, InR a b c p q → |p| ≤ B ∧ |q| ≤ B) (hst : ∃ p0 q0 : ℝ, ∀ j, (c j : ℝ) < (a j : ℝ) * q0 - (b j : ℝ) * p0)
    (p q : ℝ) (h : InR a b c p q) : ∃ cell ∈ cellsIn a b c B, cellIneq cell.1 cell.2.1 cell.2.2 p q := by
  obtain ⟨p0, q0, h0⟩ := hst
  set Z : Set (ℝ × ℝ) := {z | ∃ cell ∈ cellsIn a b c B, cellIneq cell.1 cell.2.1 cell.2.2 z.1 z.2} with hZ
  have hZc : IsClosed Z := by
    have : Z = ⋃ cell ∈ (cellsIn a b c B : Set (Bool × ℤ × ℤ)), {z : ℝ × ℝ | cellIneq cell.1 cell.2.1 cell.2.2 z.1 z.2} := by
      ext z; simp [hZ]
    rw [this]
    exact (Finset.finite_toSet _).isClosed_biUnion (fun cell _ => cellIneq_closed _ _ _)
  let f : ℝ → ℝ × ℝ := fun t => ((1 - t) * p + t * p0, (1 - t) * q + t * q0)
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = (p, q) := by simp [f]
  have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (p, q)) := by
    rw [← hf0]; exact (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ Z := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    refine strict_cell a b c hD B hB _ _ (fun j => ?_)
    have e := h j
    have e0 := h0 j
    show (c j : ℝ) < (a j : ℝ) * ((1 - t) * q + t * q0) - (b j : ℝ) * ((1 - t) * p + t * p0)
    nlinarith [mul_pos ht0 (sub_pos.mpr e0), mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr e)]
  have hmem : (p, q) ∈ closure Z := mem_closure_of_tendsto htend hev
  rw [hZc.closure_eq] at hmem
  exact hmem

end cover

end Erdos634.Draft.Wk43

#print axioms Erdos634.Draft.Wk43.cover_R
