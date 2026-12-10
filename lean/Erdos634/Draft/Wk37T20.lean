import Mathlib
import Erdos634.Draft.Wk37L19B
import Erdos634.Draft.LaczFormal4a
import Erdos634.Draft.LaczFormalRG9Geo
import Erdos634.Draft.LaczFormalRG4AngleSum
import Erdos634.Draft.LaczFormalRGExt
import Erdos634.Draft.LaczFormalRGWalk2

/-!
# Wk37T20: Laczkovich, Combinatorica 10 (1990), Theorem 20 (iii) and (iv), as printed (2026-11-25)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Definition 17, Theorem 20, p. 294), Beeson-Zhang (the vertex-angle layer `scorner_A`).

Printed Theorem 20.  "Suppose that the triangle `Delta` tiles the convex polygon `P`.  Then (i) `F_P subset F_Delta`, (ii) `t_P = t_Delta <= r_Delta <= 2`,
(iii) `r_P <= r_Delta`, and (iv) if `r_P = 0` then `r_Delta <= 1`."   This file proves (iii) and (iv).  (i) and (ii) are NOT done here (they need Theorem 2 and Theorem 14).

Formalization.  "`Delta` tiles `P`": `D : SimRD N` (a `RegionDissection` into triangles each having, up to a permutation of the corners, the three angles of the model `Delta = D.model`;
no size condition, so similar triangles, reflections allowed) with `D.region = P.carrier`, `P : ConvPoly M` a strictly convex polygon (the corpus's `ConvPoly`: no straight angles, which
is what "the angles `delta_i` of `P`" means; it is the same class used for DCG48 Theorem 2.1).  `rPoly delta = dim_Q span_Q {delta_i} - 1` (Definition 17, `r_P`), `rAng` of `Wk37L19B` (`r_Delta`).
* `thm20_iii`: `rPoly P.angle <= rAng alpha beta gamma`.  Proof (printed): at a vertex `V` of `P` the tile corners add up to the angle `delta = a alpha + b beta + c gamma` with `a, b, c` natural numbers
  (`scorner_A`, with `HasFansC` from `hasFansC_poly`), so `L_P <= L_Delta`.
* `thm20_iv`: `rPoly P.angle = 0 -> rAng alpha beta gamma <= 1`.  Proof (printed): `delta < pi` forces one of `a, b, c` to be zero; `delta in Q pi`, so `(a - r) alpha + (b - r) beta - r gamma = 0` is a
  non-trivial rational relation (`r = 0` would give `delta = 0`), whence `dim L_Delta <= 2`.
Witness: `Wk37T20Wit.thm20_iii_witness` applies `thm20_iii` to the corpus's regular octagon tiling (`ConvPoly 8`, 8 congruent triangles).  No witness for the hypothesis `r_P = 0` of (iv) (named gap).
-/

open scoped Classical

namespace Erdos634.Draft.Wk37T20

open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.Graph
open Erdos634.Draft.Wk37L19B

/-- `r_P = dim_Q L_P - 1` for a family of angles. -/
noncomputable def rPoly {M : ℕ} (δ : Fin M → ℝ) : ℕ := Module.finrank ℚ (Submodule.span ℚ (Set.range δ)) - 1

theorem range_vec3 (a0 a1 a2 : ℝ) : Set.range ![a0, a1, a2] = ({a0, a1, a2} : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem mem_L (a0 a1 a2 : ℝ) (l : Fin 3) : ![a0, a1, a2] l ∈ LAng a0 a1 a2 := by
  fin_cases l <;> exact Submodule.subset_span (by simp)

/-- the corner sum at a polygon vertex lies in `L_Delta` -/
theorem sAsum_mem {N : ℕ} (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (X : Plane) :
    sAsum D idx X ∈ LAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) := by
  unfold sAsum
  refine Submodule.sum_mem _ (fun l _ => ?_)
  have h1 : D.model.angleAt l = ![D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] l := by
    fin_cases l <;> rfl
  have h2 := Submodule.smul_mem (LAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2))
    (scnt D idx X l : ℚ) (mem_L (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) l)
  rw [← h1] at h2
  simpa [Rat.smul_def] using h2

/-- at every vertex of `P`: the polygon angle is the corner sum of the tiles -/
theorem angle_eq_sAsum {N M : ℕ} [NeZero M] (D : SimRD N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidx : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (i : Fin M) :
    sAsum D idx (P.v i) = P.angle i := by
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have h := scorner_A D P hreg idx hidx (i - 1) (poly_vertex_is_tile_vertex D.toRegionDissection P hreg (i - 1 + 1))
  simpa using h

/-- **Theorem 20 (iii)**: `r_P <= r_Delta`. -/
theorem thm20_iii {N M : ℕ} [NeZero M] (D : SimRD N) (P : ConvPoly M) (hreg : D.region = P.carrier) :
    rPoly P.angle ≤ rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) := by
  obtain ⟨idx, hidx⟩ := D.exists_idx
  have hmem : ∀ i, P.angle i ∈ LAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) := by
    intro i
    rw [← angle_eq_sAsum D P hreg idx hidx i]
    exact sAsum_mem D idx _
  have hle : Submodule.span ℚ (Set.range P.angle) ≤ LAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have := Submodule.finrank_mono hle
  unfold rPoly rAng
  omega

/-- arithmetic core of (iv) -/
theorem not_li_of_rel (a0 a1 a2 : ℝ) (hs : a0 + a1 + a2 = Real.pi) (n0 n1 n2 : ℕ) (r : ℚ)
    (hδ : (n0 : ℝ) * a0 + n1 * a1 + n2 * a2 = (r : ℝ) * Real.pi)
    (hlt : (n0 : ℝ) * a0 + n1 * a1 + n2 * a2 < Real.pi) (hpos : 0 < (n0 : ℝ) * a0 + n1 * a1 + n2 * a2) :
    ¬ LinearIndependent ℚ ![a0, a1, a2] := by
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![(n0 : ℚ) - r, (n1 : ℚ) - r, (n2 : ℚ) - r], ?_, ?_⟩
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Rat.smul_def]
    push_cast
    linear_combination hδ - (r : ℝ) * hs
  · by_contra hcon
    push_neg at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    have h2 := hcon 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    have e0 : (n0 : ℚ) = r := by linarith
    have e1 : (n1 : ℚ) = r := by linarith
    have e2 : (n2 : ℚ) = r := by linarith
    have e0' : (n0 : ℝ) = (r : ℝ) := by exact_mod_cast e0
    have e1' : (n1 : ℝ) = (r : ℝ) := by exact_mod_cast e1
    have e2' : (n2 : ℝ) = (r : ℝ) := by exact_mod_cast e2
    have hr1 : (r : ℝ) < 1 := by
      have : (r : ℝ) * Real.pi < 1 * Real.pi := by rw [← hδ]; linarith
      exact lt_of_mul_lt_mul_right this Real.pi_pos.le
    have hn0 : n0 = 0 := by
      have : (n0 : ℝ) < 1 := by rw [e0']; exact hr1
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    have hr0 : (r : ℝ) = 0 := by rw [← e0', hn0]; simp
    rw [hr0] at hδ
    linarith

theorem finrank_le_two_of_not_li (a0 a1 a2 : ℝ) (h : ¬ LinearIndependent ℚ ![a0, a1, a2]) :
    Module.finrank ℚ (LAng a0 a1 a2) ≤ 2 := by
  have h1 := linearIndependent_iff_card_eq_finrank_span (R := ℚ) (b := ![a0, a1, a2])
  have h2 := finrank_L_le a0 a1 a2
  unfold Set.finrank at h1
  rw [range_vec3] at h1
  have h3 : ¬ (Fintype.card (Fin 3) = Module.finrank ℚ (Submodule.span ℚ ({a0, a1, a2} : Set ℝ))) := fun hh => h (h1.mpr hh)
  have h4 : Module.finrank ℚ (Submodule.span ℚ ({a0, a1, a2} : Set ℝ)) = Module.finrank ℚ (LAng a0 a1 a2) := rfl
  rw [h4] at h3
  simp only [Fintype.card_fin] at h3
  omega

/-- **Theorem 20 (iv)**: if `r_P = 0` then `r_Delta <= 1`. -/
theorem thm20_iv {N M : ℕ} [NeZero M] (D : SimRD N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (h0 : rPoly P.angle = 0) :
    rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) ≤ 1 := by
  obtain ⟨idx, hidx⟩ := D.exists_idx
  set a0 := D.model.angleAt 0
  set a1 := D.model.angleAt 1
  set a2 := D.model.angleAt 2
  have hs : a0 + a1 + a2 = Real.pi := Erdos634.Geometry.cornerAngle_sum D.model
  -- all angles of P are rational multiples of pi
  set Lp := Submodule.span ℚ (Set.range P.angle) with hLp
  have hsum := poly_angle_sum P
  have hpiLp : Real.pi ∈ Lp := by
    have hM : 1 ≤ M - 2 := by have := P.three_le; omega
    have hsm : ∑ i : Fin M, P.angle i ∈ Lp :=
      Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)
    have h2 := Submodule.smul_mem Lp (((M - 2 : ℕ) : ℚ)⁻¹) hsm
    rw [hsum, Rat.smul_def] at h2
    have hne : ((M - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : M - 2 ≠ 0)
    have : (((M - 2 : ℕ) : ℚ)⁻¹ : ℝ) * (((M - 2 : ℕ) : ℝ) * Real.pi) = Real.pi := by
      push_cast; field_simp
    rw [show (((((M - 2 : ℕ) : ℚ)⁻¹ : ℚ)) : ℝ) = (((M - 2 : ℕ) : ℝ))⁻¹ by push_cast; rfl] at h2
    rwa [show ((((M - 2 : ℕ) : ℝ))⁻¹) * (((M - 2 : ℕ) : ℝ) * Real.pi) = Real.pi by field_simp] at h2
  have h0' : Module.finrank ℚ Lp - 1 = 0 := h0
  have hfin : Module.finrank ℚ Lp ≤ 1 := by omega
  haveI : Module.Finite ℚ Lp := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hpi0 : (⟨Real.pi, hpiLp⟩ : Lp) ≠ 0 := fun h => Real.pi_pos.ne' (congrArg Subtype.val h)
  have hfin1 : Module.finrank ℚ Lp = 1 := by
    have : 0 < Module.finrank ℚ Lp := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hpi0⟩
    omega
  have hone := (finrank_eq_one_iff_of_nonzero' _ hpi0).mp hfin1
  -- the angle at the vertex 0
  obtain ⟨r, hr⟩ := hone ⟨P.angle 0, Submodule.subset_span ⟨0, rfl⟩⟩
  have hδr : P.angle 0 = (r : ℝ) * Real.pi := by
    have := congrArg Subtype.val hr
    simp only [Submodule.coe_smul] at this
    rw [← this, Rat.smul_def]
  have hA := angle_eq_sAsum D P hreg idx hidx 0
  unfold sAsum at hA
  simp only [Fin.sum_univ_three] at hA
  have hb := Erdos634.Draft.LaczFormal.RG.polyAngle_bounds P 0
  have hli := not_li_of_rel a0 a1 a2 hs (scnt D idx (P.v 0) 0) (scnt D idx (P.v 0) 1) (scnt D idx (P.v 0) 2) r
    (by rw [hA, hδr]) (by rw [hA]; exact hb.2) (by rw [hA]; exact hb.1)
  have := finrank_le_two_of_not_li a0 a1 a2 hli
  unfold rAng; omega

end Erdos634.Draft.Wk37T20

#print axioms Erdos634.Draft.Wk37T20.thm20_iii
#print axioms Erdos634.Draft.Wk37T20.thm20_iv
