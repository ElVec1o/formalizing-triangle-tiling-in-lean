import Erdos634.Draft.LaczFormalIVcHexWit
import Erdos634.Draft.LaczFormalThm21Def
import Erdos634.Draft.LaczFormalRGCaseVWit
import Erdos634.SssCongruent
import Erdos634.CertGeom
import Erdos634.Draft.LaczFormal9z3

/-!
# Laczkovich DCG 48 (2012), Theorem 2.1 (i), existence for EVERY parallelogram: the `p × q` grid of congruent triangles

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012), Sect. 2, existence discussion (i); Lemma 4.1), Beeson, Beeson-Zhang.
Formalization debt, not /goal progress.

Printed (p. 334): "Let `A` be a parallelogram of sides `d1, d2` and angles `γ`, `α+β` with `d1/d2 = (p/q)(sin α/sin β)`.  Then `A` can be decomposed into `pq`
congruent parallelograms of sides `a` and `b`, each decomposed into two congruent triangles of angles `α, β, γ`.  The tiling is regular."
Lean (`para_tiling`): for ANY `P : ConvPoly 4` with `v0 + v2 = v1 + v3` and any `p, q ≥ 1` there is a `PolyTiling (p*q*2) 4` of `P` (so `T.P = P`),
`RegularPQ`, whose tile has the sides `|v1-v0|/p`, `|v3-v0|/q` around the angle `γ = P.angle 0` (model vertex 2).
The cells are `Par g u w` (grid translates of the cell `[0,1]u + [0,1]w`), each cut along the diagonal into two point-reflected copies (`HexCell.cell_cover`, `cell_sep`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement Erdos634.CertCoord
  Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Laczkovich9z5

/-- grid data: origin `o`, cell edge vectors `u`, `w` (independent). -/
structure Cfg where
  o0 : ℝ
  o1 : ℝ
  u0 : ℝ
  u1 : ℝ
  w0 : ℝ
  w1 : ℝ
  hD : u0 * w1 - u1 * w0 ≠ 0

namespace Cfg
variable (c : Cfg)

def gx (i j : ℕ) : ℝ := c.o0 + i * c.u0 + j * c.w0
def gy (i j : ℕ) : ℝ := c.o1 + i * c.u1 + j * c.w1

/-- lower tile of the cell `(i, j)` -/
noncomputable def lo (i j : ℕ) : Tri := ct (c.gx i j) (c.gy i j) c.u0 c.u1 c.w0 c.w1 c.hD
/-- upper tile (point reflection of the lower one in the centre of the cell) -/
noncomputable def up (i j : ℕ) : Tri :=
  ct (c.gx i j + c.u0 + c.w0) (c.gy i j + c.u1 + c.w1) (-c.u0) (-c.u1) (-c.w0) (-c.w1) (hD2 c.hD)
def cell (i j : ℕ) : Set Plane := Par (c.gx i j) (c.gy i j) c.u0 c.u1 c.w0 c.w1
/-- the whole `p × q` parallelogram -/
def big (p q : ℕ) : Set Plane := Par c.o0 c.o1 (p * c.u0) (p * c.u1) (q * c.w0) (q * c.w1)

theorem cover (i j : ℕ) : (c.lo i j).carrier ∪ (c.up i j).carrier = c.cell i j := cell_cover c.hD

theorem lo_sub (i j : ℕ) : (c.lo i j).carrier ⊆ c.cell i j := by
  rw [← c.cover i j]; exact Set.subset_union_left
theorem up_sub (i j : ℕ) : (c.up i j).carrier ⊆ c.cell i j := by
  rw [← c.cover i j]; exact Set.subset_union_right

theorem sep (i j : ℕ) : Disjoint (interior (c.lo i j).carrier) (interior (c.up i j).carrier) := by
  obtain ⟨f, k, hf, h1, h2⟩ := cell_sep (g0 := c.gx i j) (g1 := c.gy i j) c.hD
  exact Erdos634.CertGeom.interiors_disjoint_of_separating f hf k h1 h2

theorem cell_sub_big (p q i j : ℕ) (hp : 0 < p) (hq : 0 < q) (hi : i < p) (hj : j < q) : c.cell i j ⊆ c.big p q := by
  rintro x ⟨l, m, hl, hl1, hm, hm1, hx0, hx1⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hiR : (i : ℝ) + 1 ≤ p := by exact_mod_cast hi
  have hjR : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨(i + l) / p, (j + m) / q, by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one hpR]; linarith
  · rw [div_le_one hqR]; linarith
  · rw [hx0]; unfold gx; field_simp; ring
  · rw [hx1]; unfold gy; field_simp; ring

theorem floor_cell (a : ℝ) (p : ℕ) (hp : 0 < p) (h0 : 0 ≤ a) (h1 : a ≤ p) :
    ∃ i : ℕ, i < p ∧ (i : ℝ) ≤ a ∧ a ≤ i + 1 := by
  by_cases hap : a < p
  · refine ⟨⌊a⌋₊, Nat.floor_lt h0 |>.mpr hap, Nat.floor_le h0, (Nat.lt_floor_add_one a).le⟩
  · have hape : a = p := le_antisymm h1 (not_lt.mp hap)
    refine ⟨p - 1, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub hp]; push_cast; linarith
    · rw [Nat.cast_sub hp]; push_cast; linarith

theorem big_sub (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    c.big p q ⊆ ⋃ (i : Fin p) (j : Fin q) (b : Fin 2), (if b = 0 then (c.lo i j).carrier else (c.up i j).carrier) := by
  rintro x ⟨s, t, hs, hs1, ht, ht1, hx0, hx1⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨i, hip, hi1, hi2⟩ := floor_cell (s * p) p hp (by positivity) (by nlinarith)
  obtain ⟨j, hjq, hj1, hj2⟩ := floor_cell (t * q) q hq (by positivity) (by nlinarith)
  simp only [Set.mem_iUnion]
  by_cases hlm : (s * p - i) + (t * q - j) ≤ 1
  · refine ⟨⟨i, hip⟩, ⟨j, hjq⟩, 0, ?_⟩
    simp only [if_true]
    refine (ct_carrier c.hD x).mpr ⟨s * p - i, t * q - j, by linarith, by linarith, hlm, ?_, ?_⟩
    · rw [hx0]; unfold gx; ring
    · rw [hx1]; unfold gy; ring
  · refine ⟨⟨i, hip⟩, ⟨j, hjq⟩, 1, ?_⟩
    simp only [show (1 : Fin 2) ≠ 0 by decide, if_false]
    refine (ct_carrier (hD2 c.hD) x).mpr ⟨1 - (s * p - i), 1 - (t * q - j), by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [hx0]; unfold gx; ring
    · rw [hx1]; unfold gy; ring

/-- distinct cells of the grid are separated by the `u`-coordinate or the `w`-coordinate functional. -/
theorem disj_cells (i j i' j' : ℕ) (h : i < i' ∨ j < j') : Disjoint (c.cell i j) (interior (c.cell i' j')) := by
  obtain ⟨D, hDg⟩ : ∃ D, c.u0 * c.w1 - c.u1 * c.w0 = D := ⟨_, rfl⟩
  have hD : D ≠ 0 := hDg ▸ c.hD
  rcases h with h | h
  · refine disj_aff (linF (c.w1 / D) (-c.w0 / D)) (linF_ne (c := c.u0) (d := c.u1) ?_)
      ((c.w1 * c.o0 - c.w0 * c.o1) / D + i + 1) ?_ ?_
    · have e : c.w1 / D * c.u0 + -c.w0 / D * c.u1 = 1 := by field_simp; rw [← hDg]; ring
      rw [e]; norm_num
    · rintro x ⟨l, m, hl, hl1, hm, hm1, hx0, hx1⟩
      rw [linF_apply, hx0, hx1]; unfold gx gy
      have : c.w1 / D * (c.o0 + i * c.u0 + j * c.w0 + l * c.u0 + m * c.w0) +
          -c.w0 / D * (c.o1 + i * c.u1 + j * c.w1 + l * c.u1 + m * c.w1) =
          (c.w1 * c.o0 - c.w0 * c.o1) / D + i + l := by
        field_simp; rw [← hDg]; ring
      rw [this]; linarith
    · rintro x ⟨l, m, hl, hl1, hm, hm1, hx0, hx1⟩
      rw [linF_apply, hx0, hx1]; unfold gx gy
      have : c.w1 / D * (c.o0 + i' * c.u0 + j' * c.w0 + l * c.u0 + m * c.w0) +
          -c.w0 / D * (c.o1 + i' * c.u1 + j' * c.w1 + l * c.u1 + m * c.w1) =
          (c.w1 * c.o0 - c.w0 * c.o1) / D + i' + l := by
        field_simp; rw [← hDg]; ring
      rw [this]
      have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
      linarith
  · refine disj_aff (linF (-c.u1 / D) (c.u0 / D)) (linF_ne (c := c.w0) (d := c.w1) ?_)
      ((c.u0 * c.o1 - c.u1 * c.o0) / D + j + 1) ?_ ?_
    · have e : -c.u1 / D * c.w0 + c.u0 / D * c.w1 = 1 := by field_simp; rw [← hDg]; ring
      rw [e]; norm_num
    · rintro x ⟨l, m, hl, hl1, hm, hm1, hx0, hx1⟩
      rw [linF_apply, hx0, hx1]; unfold gx gy
      have : -c.u1 / D * (c.o0 + i * c.u0 + j * c.w0 + l * c.u0 + m * c.w0) +
          c.u0 / D * (c.o1 + i * c.u1 + j * c.w1 + l * c.u1 + m * c.w1) =
          (c.u0 * c.o1 - c.u1 * c.o0) / D + j + m := by
        field_simp; rw [← hDg]; ring
      rw [this]; linarith
    · rintro x ⟨l, m, hl, hl1, hm, hm1, hx0, hx1⟩
      rw [linF_apply, hx0, hx1]; unfold gx gy
      have : -c.u1 / D * (c.o0 + i' * c.u0 + j' * c.w0 + l * c.u0 + m * c.w0) +
          c.u0 / D * (c.o1 + i' * c.u1 + j' * c.w1 + l * c.u1 + m * c.w1) =
          (c.u0 * c.o1 - c.u1 * c.o0) / D + j' + m := by
        field_simp; rw [← hDg]; ring
      rw [this]
      have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
      linarith

/-! ### the dissection -/

/-- the model tile `(g+u, g+w, g)` at `g = 0` -/
noncomputable def model : Tri := ct 0 0 c.u0 c.u1 c.w0 c.w1 c.hD

theorem ct_iso_gen (g0 g1 u0' u1' w0' w1' : ℝ) (hD' : u0' * w1' - u1' * w0' ≠ 0)
    (h1 : (u0' - w0') ^ 2 + (u1' - w1') ^ 2 = (c.u0 - c.w0) ^ 2 + (c.u1 - c.w1) ^ 2)
    (h2 : w0' ^ 2 + w1' ^ 2 = c.w0 ^ 2 + c.w1 ^ 2) (h3 : u0' ^ 2 + u1' ^ 2 = c.u0 ^ 2 + c.u1 ^ 2) :
    ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((ct g0 g1 u0' u1' w0' w1' hD').pts k) = c.model.pts k := by
  refine iso_of_dist3 ?_ ?_ ?_
  · show dist (mkPt (g0 + u0') (g1 + u1')) (mkPt (g0 + w0') (g1 + w1')) =
      dist (mkPt (0 + c.u0) (0 + c.u1)) (mkPt (0 + c.w0) (0 + c.w1))
    refine Erdos634.SssCongruent.dist_of_sq ?_
    rw [sqd_mk, sqd_mk]; linear_combination h1
  · show dist (mkPt (g0 + w0') (g1 + w1')) (mkPt g0 g1) = dist (mkPt (0 + c.w0) (0 + c.w1)) (mkPt 0 0)
    refine Erdos634.SssCongruent.dist_of_sq ?_
    rw [sqd_mk, sqd_mk]; linear_combination h2
  · show dist (mkPt g0 g1) (mkPt (g0 + u0') (g1 + u1')) = dist (mkPt 0 0) (mkPt (0 + c.u0) (0 + c.u1))
    refine Erdos634.SssCongruent.dist_of_sq ?_
    rw [sqd_mk, sqd_mk]; linear_combination h3

theorem lo_iso (i j : ℕ) : ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((c.lo i j).pts k) = c.model.pts k :=
  c.ct_iso_gen _ _ _ _ _ _ c.hD rfl rfl rfl

theorem up_iso (i j : ℕ) : ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((c.up i j).pts k) = c.model.pts k :=
  c.ct_iso_gen _ _ _ _ _ _ (hD2 c.hD) (by ring) (by ring) (by ring)

theorem up_pts1 (i j : ℕ) : (c.up i j).pts 1 = (c.lo i j).pts 0 := mkPt_congr (by ring) (by ring)
theorem up_pts0 (i j : ℕ) : (c.up i j).pts 0 = (c.lo i j).pts 1 := mkPt_congr (by ring) (by ring)

/-- the tile with a code `((i, j), b)`: lower for `b = 0`, upper for `b = 1` -/
noncomputable def tileOf (p q : ℕ) (y : (Fin p × Fin q) × Fin 2) : Tri :=
  if y.2 = 0 then c.lo y.1.1 y.1.2 else c.up y.1.1 y.1.2

theorem tileOf_zero (p q : ℕ) (a : Fin p) (b : Fin q) : c.tileOf p q ((a, b), 0) = c.lo a b := by simp [tileOf]
theorem tileOf_one (p q : ℕ) (a : Fin p) (b : Fin q) : c.tileOf p q ((a, b), 1) = c.up a b := by
  simp [tileOf]

theorem tileOf_sub (p q : ℕ) (y : (Fin p × Fin q) × Fin 2) : (c.tileOf p q y).carrier ⊆ c.cell y.1.1 y.1.2 := by
  obtain ⟨⟨a, b⟩, e⟩ := y
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h2 e with rfl | rfl
  · rw [tileOf_zero]; exact c.lo_sub a b
  · rw [tileOf_one]; exact c.up_sub a b

theorem tileOf_disj (p q : ℕ) (y y' : (Fin p × Fin q) × Fin 2) (h : y ≠ y') :
    Disjoint (interior (c.tileOf p q y).carrier) (interior (c.tileOf p q y').carrier) := by
  have hsubA := c.tileOf_sub p q y
  have hsubB := c.tileOf_sub p q y'
  by_cases hcell : y.1 = y'.1
  · obtain ⟨⟨a, b⟩, e⟩ := y
    obtain ⟨⟨a', b'⟩, e'⟩ := y'
    simp only at hcell
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcell
    have he : e ≠ e' := fun h' => h (by rw [h'])
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h2 e with rfl | rfl <;> rcases h2 e' with rfl | rfl
    · exact absurd rfl he
    · rw [tileOf_zero, tileOf_one]; exact c.sep a b
    · rw [tileOf_zero, tileOf_one]; exact (c.sep a b).symm
    · exact absurd rfl he
  · have hv : (y.1.1.val, y.1.2.val) ≠ (y'.1.1.val, y'.1.2.val) := by
      intro hh
      apply hcell
      obtain ⟨h1, h2⟩ := Prod.mk.inj hh
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hv' : y.1.1.val ≠ y'.1.1.val ∨ y.1.2.val ≠ y'.1.2.val := by
      by_contra hn
      push_neg at hn
      exact hv (by rw [hn.1, hn.2])
    rcases lt_trichotomy y.1.1.val y'.1.1.val with h1 | h1 | h1
    · exact Disjoint.mono (interior_subset.trans hsubA) (interior_mono hsubB) (c.disj_cells _ _ _ _ (Or.inl h1))
    · rcases lt_trichotomy y.1.2.val y'.1.2.val with h2 | h2 | h2
      · exact Disjoint.mono (interior_subset.trans hsubA) (interior_mono hsubB) (c.disj_cells _ _ _ _ (Or.inr h2))
      · exfalso
        rcases hv' with a | a
        · exact a h1
        · exact a h2
      · exact (Disjoint.mono (interior_subset.trans hsubB) (interior_mono hsubA) (c.disj_cells _ _ _ _ (Or.inr h2))).symm
    · exact (Disjoint.mono (interior_subset.trans hsubB) (interior_mono hsubA) (c.disj_cells _ _ _ _ (Or.inl h1))).symm

theorem tileOf_iso (p q : ℕ) (y : (Fin p × Fin q) × Fin 2) :
    ∃ f : Plane ≃ᵢ Plane, ∀ v, f ((c.tileOf p q y).pts v) = c.model.pts v := by
  obtain ⟨⟨a, b⟩, e⟩ := y
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h2 e with rfl | rfl
  · rw [tileOf_zero]; exact c.lo_iso a b
  · rw [tileOf_one]; exact c.up_iso a b

/-- the index equivalence `((i, j), b) ↔ Fin (p q 2)` -/
def eqv (p q : ℕ) : ((Fin p × Fin q) × Fin 2) ≃ Fin (p * q * 2) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

/-- **the grid dissection**: the `p × q` parallelogram `big`, `p q 2` congruent tiles (two per cell). -/
noncomputable def gridC (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (R : Set Plane) (hR : R = c.big p q) :
    CongruentRegionDissection (p * q * 2) where
  region := R
  tile := fun k => c.tileOf p q ((eqv p q).symm k)
  covers := by
    rw [hR]
    apply Set.Subset.antisymm
    · intro x hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx
      have h1 := c.tileOf_sub p q ((eqv p q).symm k) hk
      exact c.cell_sub_big p q _ _ hp hq (((eqv p q).symm k).1.1.isLt) (((eqv p q).symm k).1.2.isLt) h1
    · intro x hx
      have := c.big_sub p q hp hq hx
      simp only [Set.mem_iUnion] at this ⊢
      obtain ⟨i, j, b, hb⟩ := this
      refine ⟨(eqv p q) ((i, j), b), ?_⟩
      rw [Equiv.symm_apply_apply]
      have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases h2 b with rfl | rfl
      · rw [tileOf_zero]; simpa using hb
      · rw [tileOf_one]; simpa [show (1 : Fin 2) ≠ 0 by decide] using hb
  interiors_disjoint := by
    intro k k' hkk
    exact c.tileOf_disj p q _ _ (fun h => hkk ((eqv p q).symm.injective h))
  model := c.model
  tiles_congruent := by
    intro k
    obtain ⟨f, hf⟩ := c.tileOf_iso p q ((eqv p q).symm k)
    exact ⟨f, Equiv.refl _, hf⟩

end Cfg

/-- generic regularity criterion: an involution of the tiles swapping the corners `0` and `1` of partners -/
theorem regular_of_swap {N : ℕ} (C : CongruentRegionDissection N) (ι : Fin N → Fin N)
    (hiso : ∀ k, ∃ f : Plane ≃ᵢ Plane, ∀ v, f ((C.tile k).pts v) = C.model.pts v)
    (h1 : ∀ k, (C.tile (ι k)).pts 1 = (C.tile k).pts 0) (h0 : ∀ k, (C.tile (ι k)).pts 0 = (C.tile k).pts 1)
    (hinv : ∀ k, ι (ι k) = k) : RegularPQ C := by
  refine ⟨fun _ => 1, fun i v => ?_, fun X => ?_⟩
  · obtain ⟨f, hf⟩ := hiso i
    exact angleAt_of_iso' f hf v
  · unfold cntR
    refine Finset.card_nbij' (fun x => (ι x.1, (1 : Fin 3))) (fun x => (ι x.1, (0 : Fin 3))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
      obtain ⟨h1', h2'⟩ := hx
      rw [h2'] at h1'
      exact ⟨by rw [h1]; exact h1', trivial⟩
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
      obtain ⟨h1', h2'⟩ := hx
      rw [h2'] at h1'
      exact ⟨by rw [h0]; exact h1', trivial⟩
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
      obtain ⟨i, k⟩ := x
      simp only at hx ⊢
      obtain ⟨h1', h2'⟩ := hx
      subst h2'
      exact Prod.ext (hinv i) rfl
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
      obtain ⟨i, k⟩ := x
      simp only at hx ⊢
      obtain ⟨h1', h2'⟩ := hx
      subst h2'
      exact Prod.ext (hinv i) rfl

namespace Cfg
variable (c : Cfg)

/-- partner code: same cell, other triangle -/
def flipB (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

theorem flip_flip (b : Fin 2) : flipB (flipB b) = b := by
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h2 b with rfl | rfl <;> simp [flipB]

theorem tileOf_flip1 (p q : ℕ) (y : (Fin p × Fin q) × Fin 2) :
    (c.tileOf p q (y.1, flipB y.2)).pts 1 = (c.tileOf p q y).pts 0 := by
  obtain ⟨⟨a, b⟩, e⟩ := y
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h2 e with rfl | rfl
  · simp only [flipB, if_true]; rw [tileOf_one, tileOf_zero]; exact c.up_pts1 a b
  · simp only [flipB, show (1 : Fin 2) ≠ 0 by decide, if_false]; rw [tileOf_zero, tileOf_one]; exact (c.up_pts0 a b).symm

theorem tileOf_flip0 (p q : ℕ) (y : (Fin p × Fin q) × Fin 2) :
    (c.tileOf p q (y.1, flipB y.2)).pts 0 = (c.tileOf p q y).pts 1 := by
  obtain ⟨⟨a, b⟩, e⟩ := y
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h2 e with rfl | rfl
  · simp only [flipB, if_true]; rw [tileOf_one, tileOf_zero]; exact c.up_pts0 a b
  · simp only [flipB, show (1 : Fin 2) ≠ 0 by decide, if_false]; rw [tileOf_zero, tileOf_one]; exact (c.up_pts1 a b).symm

theorem gridC_regular (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (R : Set Plane) (hR : R = c.big p q) :
    RegularPQ (c.gridC p q hp hq R hR) := by
  refine regular_of_swap _ (fun k => (eqv p q) (((eqv p q).symm k).1, flipB ((eqv p q).symm k).2)) ?_ ?_ ?_ ?_
  · intro k
    exact c.tileOf_iso p q ((eqv p q).symm k)
  · intro k
    show (c.tileOf p q ((eqv p q).symm (eqv p q (((eqv p q).symm k).1, flipB ((eqv p q).symm k).2)))).pts 1 = _
    rw [Equiv.symm_apply_apply]; exact c.tileOf_flip1 p q _
  · intro k
    show (c.tileOf p q ((eqv p q).symm (eqv p q (((eqv p q).symm k).1, flipB ((eqv p q).symm k).2)))).pts 0 = _
    rw [Equiv.symm_apply_apply]; exact c.tileOf_flip0 p q _
  · intro k
    simp only [Equiv.symm_apply_apply, flip_flip, Prod.mk.eta, Equiv.apply_symm_apply]

end Cfg

section para

theorem plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext k; fin_cases k
  · exact h0
  · exact h1

theorem sqrt_scale (X q : ℝ) (hq : 0 < q) : Real.sqrt X / q = Real.sqrt (X / q ^ 2) := by
  rw [Real.sqrt_div' X (sq_nonneg q), Real.sqrt_sq hq.le]

/-- **Laczkovich DCG 48 (2012), Thm 2.1 (i): existence for every parallelogram.**  For any parallelogram `P` (a `ConvPoly 4` with `v0 + v2 = v1 + v3`) and any `p, q ≥ 1`
there is a regular tiling of `P` by `p q 2` congruent triangles whose sides around the angle `γ = P.angle 0` are `|v1 - v0| / p` and `|v3 - v0| / q`
(`slen 1` is the side from the model vertex 2 to model vertex 0, `slen 0` from vertex 1 to vertex 2). -/
theorem para_tiling (P : ConvPoly 4) (hpg : P.v 0 + P.v 2 = P.v 1 + P.v 3) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ T : PolyTiling (p * q * 2) 4, T.P = P ∧ RegularPQ T.C ∧ slen T.C 0 = dist (P.v 0) (P.v 3) / q ∧
      slen T.C 1 = dist (P.v 0) (P.v 1) / p ∧ angleAt T.C.model 2 = P.angle 0 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcr : 0 < cross2 (P.v 1 - P.v 0) (P.v 3 - P.v 0) := by
    have := P.left 0 3 (by decide) (by decide)
    simpa using this
  have hcr' : 0 < (P.v 1 0 - P.v 0 0) * (P.v 3 1 - P.v 0 1) - (P.v 1 1 - P.v 0 1) * (P.v 3 0 - P.v 0 0) := by
    simpa [cross2] using hcr
  have hD : ((P.v 1 0 - P.v 0 0) / p) * ((P.v 3 1 - P.v 0 1) / q) - ((P.v 1 1 - P.v 0 1) / p) * ((P.v 3 0 - P.v 0 0) / q) ≠ 0 := by
    have : ((P.v 1 0 - P.v 0 0) / p) * ((P.v 3 1 - P.v 0 1) / q) - ((P.v 1 1 - P.v 0 1) / p) * ((P.v 3 0 - P.v 0 0) / q) =
        ((P.v 1 0 - P.v 0 0) * (P.v 3 1 - P.v 0 1) - (P.v 1 1 - P.v 0 1) * (P.v 3 0 - P.v 0 0)) / (p * q) := by
      field_simp
    rw [this]; positivity
  let c : Cfg := ⟨P.v 0 0, P.v 0 1, (P.v 1 0 - P.v 0 0) / p, (P.v 1 1 - P.v 0 1) / p, (P.v 3 0 - P.v 0 0) / q, (P.v 3 1 - P.v 0 1) / q, hD⟩
  have hR : P.carrier = c.big p q := by
    rw [poly4_carrier P hpg]
    ext x
    constructor
    · rintro ⟨s, hs, t, ht, hx⟩
      refine ⟨s, t, hs.1, hs.2, ht.1, ht.2, ?_, ?_⟩
      · rw [hx]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        show _ = P.v 0 0 + s * (↑p * ((P.v 1 0 - P.v 0 0) / ↑p)) + t * (↑q * ((P.v 3 0 - P.v 0 0) / ↑q))
        field_simp
      · rw [hx]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        show _ = P.v 0 1 + s * (↑p * ((P.v 1 1 - P.v 0 1) / ↑p)) + t * (↑q * ((P.v 3 1 - P.v 0 1) / ↑q))
        field_simp
    · rintro ⟨s, t, hs, hs1, ht, ht1, hx0, hx1⟩
      refine ⟨s, ⟨hs, hs1⟩, t, ⟨ht, ht1⟩, plane_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [hx0]
        show P.v 0 0 + s * (↑p * ((P.v 1 0 - P.v 0 0) / ↑p)) + t * (↑q * ((P.v 3 0 - P.v 0 0) / ↑q)) = _
        field_simp
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [hx1]
        show P.v 0 1 + s * (↑p * ((P.v 1 1 - P.v 0 1) / ↑p)) + t * (↑q * ((P.v 3 1 - P.v 0 1) / ↑q)) = _
        field_simp
  refine ⟨⟨c.gridC p q hp hq P.carrier hR, P, rfl⟩, rfl, c.gridC_regular p q hp hq P.carrier hR, ?_, ?_, ?_⟩
  · show dist (mkPt (0 + c.w0) (0 + c.w1)) (mkPt 0 0) = _
    rw [Erdos634.Laczkovich9z3.dist_plane, Erdos634.Laczkovich9z3.dist_plane, sqrt_scale _ _ hqR]
    congr 1
    simp only [mkPt_zero, mkPt_one]
    show (0 + (P.v 3 0 - P.v 0 0) / ↑q - 0) ^ 2 + (0 + (P.v 3 1 - P.v 0 1) / ↑q - 0) ^ 2 = _
    field_simp; ring
  · show dist (mkPt 0 0) (mkPt (0 + c.u0) (0 + c.u1)) = _
    rw [Erdos634.Laczkovich9z3.dist_plane, Erdos634.Laczkovich9z3.dist_plane, sqrt_scale _ _ hpR]
    congr 1
    simp only [mkPt_zero, mkPt_one]
    show (0 - (0 + (P.v 1 0 - P.v 0 0) / ↑p)) ^ 2 + (0 - (0 + (P.v 1 1 - P.v 0 1) / ↑p)) ^ 2 = _
    field_simp; ring
  · show EuclideanGeometry.angle (mkPt (0 + c.u0) (0 + c.u1)) (mkPt 0 0) (mkPt (0 + c.w0) (0 + c.w1)) = _
    unfold ConvPoly.angle cornerAngle EuclideanGeometry.angle
    have e0 : (0 : Fin 4) - 1 = 3 := by decide
    have e1 : (0 : Fin 4) + 1 = 1 := by decide
    rw [e0, e1]
    have hu0 : c.u0 = 1 / (p : ℝ) * (P.v 1 0 - P.v 0 0) := by
      show (P.v 1 0 - P.v 0 0) / (p : ℝ) = _; ring
    have hu1 : c.u1 = 1 / (p : ℝ) * (P.v 1 1 - P.v 0 1) := by
      show (P.v 1 1 - P.v 0 1) / (p : ℝ) = _; ring
    have hw0 : c.w0 = 1 / (q : ℝ) * (P.v 3 0 - P.v 0 0) := by
      show (P.v 3 0 - P.v 0 0) / (q : ℝ) = _; ring
    have hw1 : c.w1 = 1 / (q : ℝ) * (P.v 3 1 - P.v 0 1) := by
      show (P.v 3 1 - P.v 0 1) / (q : ℝ) = _; ring
    have hu : mkPt (0 + c.u0) (0 + c.u1) -ᵥ mkPt 0 0 = (1 / (p : ℝ)) • (P.v 1 -ᵥ P.v 0) :=
      plane_ext (by simp [mkPt, hu0]) (by simp [mkPt, hu1])
    have hw : mkPt (0 + c.w0) (0 + c.w1) -ᵥ mkPt 0 0 = (1 / (q : ℝ)) • (P.v 3 -ᵥ P.v 0) :=
      plane_ext (by simp [mkPt, hw0]) (by simp [mkPt, hw1])
    rw [hu, hw, InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (by positivity), InnerProductGeometry.angle_comm]

end para

end Erdos634.Laczkovich9z5

#print axioms Erdos634.Laczkovich9z5.para_tiling
