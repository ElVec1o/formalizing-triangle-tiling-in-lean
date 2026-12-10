import Mathlib
import Erdos634.Draft.Wk77A
import Erdos634.Draft.Wk30L43Corner
import Erdos634.Draft.LaczFormalRG4Wit
import Erdos634.Draft.LaczFormalIVcHexWit
import Erdos634.CertGeom
import Erdos634.CertCoord
import Erdos634.SssCongruent
import Erdos634.Draft.L32Fan3B

/-!
# Wk77E: a witness for DCG 48 Lemma 4.4 (2026-11-28)

NOTE, UNAUDITED beyond the build.  No label is raised by this file.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 4.4), Beeson, Beeson-Zhang.

Lemma 4.4 had NO witness (the translated-parallelogram tilings have `c` on a diagonal only).  Here: the rectangle `[0,4] x [0,2]` cut into 8 right isosceles triangles with hypotenuse `c = 2` and legs
`a = b = sqrt 2` (so `c` is not a nonnegative rational combination of `a, b`).  The labelling puts `alpha` / `beta` at the two acute corners so that `#alpha = #beta` at EVERY point (regular tiling).
The bottom side has the interior tiling vertex `(2,0)`, normal (counts `(1,1,1)`), and carries two tiles with their hypotenuses on it.  All hypotheses of Lemma 4.4 (i), (ii) hold non-vacuously.
Negative control: the inverted triangle at `(2,0)` is not supported by the bottom side.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord Erdos634.CertGeom

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk77E

/-- vertex table: (`alpha` corner, `beta` corner, right angle). -/
def co : Fin 8 → Fin 3 → ℝ × ℝ :=
  ![![(0, 0), (2, 0), (1, 1)], ![(2, 0), (4, 0), (3, 1)], ![(1, 1), (3, 1), (2, 0)], ![(2, 2), (0, 2), (1, 1)],
    ![(4, 2), (2, 2), (3, 1)], ![(3, 1), (1, 1), (2, 2)], ![(0, 2), (0, 0), (1, 1)], ![(4, 0), (4, 2), (3, 1)]]

noncomputable def tbl (i : Fin 8) (k : Fin 3) : Plane := mkPt (co i k).1 (co i k).2

theorem hdet (i : Fin 8) : det3 (co i 0).1 (co i 0).2 (co i 1).1 (co i 1).2 (co i 2).1 (co i 2).2 ≠ 0 := by
  fin_cases i <;> simp [co, det3] <;> norm_num

noncomputable def T (i : Fin 8) : Tri :=
  mkTri (co i 0).1 (co i 0).2 (co i 1).1 (co i 1).2 (co i 2).1 (co i 2).2 (hdet i)

theorem T_pts (i : Fin 8) (k : Fin 3) : (T i).pts k = tbl i k := by
  fin_cases k <;> rfl

theorem dsq (a b c d : ℝ) : dist (mkPt a b) (mkPt c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := dist_sq_mkPt _ _ _ _

theorem hdist (i : Fin 8) (k k' : Fin 3) : dist ((T i).pts k) ((T i).pts k') = dist ((T 0).pts k) ((T 0).pts k') := by
  rw [T_pts, T_pts, T_pts, T_pts]
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp ?_
  unfold tbl
  rw [dsq, dsq]
  fin_cases i <;> fin_cases k <;> fin_cases k' <;> (simp [co] <;> norm_num)

theorem tcong (i : Fin 8) : (T i).Congruent (T 0) := Erdos634.SssCongruent.congruent_of_dist (hdist i)

/-- a triangle lies on one side of a linear functional if its vertices do. -/
theorem le_on (i : Fin 8) (a b c : ℝ) (h : ∀ k, a * (co i k).1 + b * (co i k).2 ≤ c) : ∀ x ∈ (T i).carrier, a * x 0 + b * x 1 ≤ c := by
  have hconv : Convex ℝ ((linF a b) ⁻¹' Set.Iic c) := (convex_Iic c).affine_preimage _
  have hsub : (T i).carrier ⊆ (linF a b) ⁻¹' Set.Iic c := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩
    show linF a b ((T i).pts k) ≤ c
    rw [linF_apply, T_pts]
    simpa [tbl] using h k
  intro x hx
  have h' : linF a b x ≤ c := hsub hx
  rwa [linF_apply] at h'

theorem ge_on (i : Fin 8) (a b c : ℝ) (h : ∀ k, c ≤ a * (co i k).1 + b * (co i k).2) : ∀ x ∈ (T i).carrier, c ≤ a * x 0 + b * x 1 := by
  intro x hx
  have := le_on i (-a) (-b) (-c) (fun k => by have := h k; linarith) x hx
  linarith

theorem sep (i j : Fin 8) (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (hi : ∀ k, a * (co i k).1 + b * (co i k).2 ≤ c)
    (hj : ∀ k, c ≤ a * (co j k).1 + b * (co j k).2) : Disjoint (interior (T i).carrier) (interior (T j).carrier) := by
  have hne : (linF a b).linear ≠ 0 := by
    rcases hab with h | h
    · exact linF_ne (c := 1) (d := 0) (by simpa using h)
    · exact linF_ne (c := 0) (d := 1) (by simpa using h)
  refine disj_int (disj_aff (linF a b) hne c ?_ ?_)
  · intro x hx; rw [linF_apply]; exact le_on i a b c hi x hx
  · intro x hx; rw [linF_apply]; exact ge_on j a b c hj x hx

/-- the separating line for each pair `i < j`: `(i, j, lo, hi, a, b, c)`. -/
theorem pair (i j : Fin 8) (h : i < j) : Disjoint (interior (T i).carrier) (interior (T j).carrier) := by
  have key : ∀ (lo hi : Fin 8) (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) → (∀ k, a * (co lo k).1 + b * (co lo k).2 ≤ c) →
      (∀ k, c ≤ a * (co hi k).1 + b * (co hi k).2) → (lo = i ∧ hi = j) ∨ (lo = j ∧ hi = i) →
      Disjoint (interior (T i).carrier) (interior (T j).carrier) := by
    intro lo hi a b c hab h1 h2 he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sep lo hi a b c hab h1 h2
    · exact (sep lo hi a b c hab h1 h2).symm
  have go : ∀ (lo hi : Fin 8) (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) → (∀ k, a * (co lo k).1 + b * (co lo k).2 ≤ c) →
      (∀ k, c ≤ a * (co hi k).1 + b * (co hi k).2) → (lo = i ∧ hi = j) ∨ (lo = j ∧ hi = i) →
      Disjoint (interior (T i).carrier) (interior (T j).carrier) := key
  have U : ((-1 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0) := Or.inr one_ne_zero
  have V : ((1 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0) := Or.inr one_ne_zero
  have H : ((0 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0) := Or.inr one_ne_zero
  fin_cases i <;> fin_cases j <;> (try (exact absurd h (by decide)))
  -- i = 0
  · exact go 0 1 1 1 2 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 0 2 1 1 2 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 0 3 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 0 4 1 1 2 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 0 5 1 1 2 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 0 6 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 0 7 1 1 2 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  -- i = 1
  · exact go 1 2 (-1) 1 (-2) U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 1 3 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 1 4 1 1 4 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 1 5 (-1) 1 (-2) U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 1 6 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 1 7 1 1 4 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  -- i = 2
  · exact go 2 3 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 2 4 1 1 4 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 2 5 0 1 1 H (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 2 6 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 2 7 1 1 4 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  -- i = 3
  · exact go 4 3 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inr ⟨rfl, rfl⟩)
  · exact go 5 3 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inr ⟨rfl, rfl⟩)
  · exact go 6 3 1 1 2 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inr ⟨rfl, rfl⟩)
  · exact go 7 3 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inr ⟨rfl, rfl⟩)
  -- i = 4
  · exact go 5 4 1 1 4 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inr ⟨rfl, rfl⟩)
  · exact go 4 6 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 7 4 (-1) 1 (-2) U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inr ⟨rfl, rfl⟩)
  -- i = 5
  · exact go 5 6 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  · exact go 5 7 1 1 4 V (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inl ⟨rfl, rfl⟩)
  -- i = 6
  · exact go 7 6 (-1) 1 0 U (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (fun k => by fin_cases k <;> (simp [co] <;> norm_num)) (Or.inr ⟨rfl, rfl⟩)

noncomputable def PR : ConvPoly 4 := parPoly 4 0 2 (by norm_num) (by norm_num)

theorem PR_mem (x : Plane) : x ∈ PR.carrier ↔ 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
  unfold PR
  rw [parPoly_carrier]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, h1, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h3, h4, by linarith, by linarith⟩

theorem combo (i : Fin 8) (x : Plane) (w0 w1 w2 : ℝ) (hs : w0 + w1 + w2 = 1) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hx : x 0 = w0 * (co i 0).1 + w1 * (co i 1).1 + w2 * (co i 2).1)
    (hy : x 1 = w0 * (co i 0).2 + w1 * (co i 1).2 + w2 * (co i 2).2) : x ∈ ⋃ j, (T j).carrier := by
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  refine mem_carrier_of_combo (T i) x ![w0, w1, w2] (by simpa using hs) ?_ ?_
  · intro k; fin_cases k
    · exact h0
    · exact h1
    · exact h2
  · show x = w0 • (T i).pts 0 + w1 • (T i).pts 1 + w2 • (T i).pts 2
    rw [T_pts, T_pts, T_pts]
    ext n; fin_cases n
    · simpa [tbl, mkPt] using hx
    · simpa [tbl, mkPt] using hy

theorem covers : (⋃ j, (T j).carrier) = PR.carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [PR_mem]
    have A : ∀ i : Fin 8, ∀ k, 0 ≤ (co i k).1 ∧ (co i k).1 ≤ 4 ∧ 0 ≤ (co i k).2 ∧ (co i k).2 ≤ 2 := by
      intro i k; fin_cases i <;> fin_cases k <;> (simp [co] <;> norm_num)
    have a := ge_on i 1 0 0 (fun k => by have := (A i k).1; linarith) x hi
    have b := le_on i 1 0 4 (fun k => by have := (A i k).2.1; linarith) x hi
    have c := ge_on i 0 1 0 (fun k => by have := (A i k).2.2.1; linarith) x hi
    have d := le_on i 0 1 2 (fun k => by have := (A i k).2.2.2; linarith) x hi
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro p hp
    rw [PR_mem] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    set x := p 0 with hx
    set y := p 1 with hy
    by_cases c1 : x ≤ y
    · by_cases c2 : x + y ≤ 2
      · refine combo 6 p ((y - x) / 2) ((2 - x - y) / 2) x (by ring) (by linarith) (by linarith) h1 ?_ ?_ <;> simp [co, ← hx, ← hy] <;> ring
      · refine combo 3 p ((x + y - 2) / 2) ((y - x) / 2) (2 - y) (by ring) (by linarith) (by linarith) (by linarith) ?_ ?_ <;> simp [co, ← hx, ← hy] <;> ring
    · by_cases c2 : x + y ≤ 2
      · refine combo 0 p ((2 - x - y) / 2) ((x - y) / 2) y (by ring) (by linarith) (by linarith) h3 ?_ ?_ <;> simp [co, ← hx, ← hy] <;> ring
      · by_cases c3 : y ≤ x - 2
        · by_cases c4 : x + y ≤ 4
          · refine combo 1 p ((4 - x - y) / 2) ((x - 2 - y) / 2) y (by ring) (by linarith) (by linarith) h3 ?_ ?_ <;> simp [co, ← hx, ← hy] <;> ring
          · refine combo 7 p ((x - y - 2) / 2) ((x + y - 4) / 2) (4 - x) (by ring) (by linarith) (by linarith) (by linarith) ?_ ?_ <;> simp [co, ← hx, ← hy] <;> ring
        · by_cases c4 : x + y ≤ 4
          · by_cases c5 : y ≤ 1
            · refine combo 2 p ((y - x + 2) / 2) ((x + y - 2) / 2) (1 - y) (by ring) (by linarith) (by linarith) (by linarith) ?_ ?_ <;> simp [co, ← hx, ← hy] <;> ring
            · refine combo 5 p ((x - y) / 2) ((4 - x - y) / 2) (y - 1) (by ring) (by linarith) (by linarith) (by linarith) ?_ ?_ <;> simp [co, ← hx, ← hy] <;> ring
          · refine combo 4 p ((x + y - 4) / 2) ((y - x + 2) / 2) (2 - y) (by ring) (by linarith) (by linarith) (by linarith) ?_ ?_ <;> simp [co, ← hx, ← hy] <;> ring

noncomputable def R8 : CongruentRegionDissection 8 where
  region := PR.carrier
  tile := T
  covers := covers
  interiors_disjoint := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact pair i j h
    · exact (pair j i h).symm
  model := T 0
  tiles_congruent := tcong

theorem R8_tile (i : Fin 8) : R8.tile i = T i := rfl
theorem R8_region : R8.region = PR.carrier := rfl
theorem R8_pts (i : Fin 8) (k : Fin 3) : (R8.tile i).pts k = tbl i k := T_pts i k

abbrev id8 : Fin 8 → Equiv.Perm (Fin 3) := fun _ => 1

theorem R8_hidx : ∀ i k k', dist ((R8.tile i).pts k) ((R8.tile i).pts k') = dist (R8.model.pts (id8 i k)) (R8.model.pts (id8 i k')) :=
  fun i k k' => hdist i k k'

theorem R8_hidxA : ∀ i v, R8.model.angleAt (id8 i v) = (R8.tile i).angleAt v := by
  intro i v
  exact (Erdos634.Draft.L32Fan3.angleAt_eq_of_dists (T i) (T 0) (hdist i 0 1) (hdist i 1 2) (hdist i 2 0) v).symm

theorem R8_regc (X : Plane) : cnt R8 id8 X 0 = cnt R8 id8 X 1 := by
  classical
  have key : ∀ i : Fin 8, tbl i 0 = tbl (![6, 0, 5, 4, 7, 2, 3, 1] i) 1 := by
    intro i; fin_cases i <;> rfl
  have key' : ∀ i : Fin 8, tbl i 1 = tbl (![1, 7, 5, 6, 3, 2, 0, 4] i) 0 := by
    intro i; fin_cases i <;> rfl
  have inv1 : ∀ i : Fin 8, (![1, 7, 5, 6, 3, 2, 0, 4] : Fin 8 → Fin 8) (![6, 0, 5, 4, 7, 2, 3, 1] i) = i := by decide
  have inv2 : ∀ i : Fin 8, (![6, 0, 5, 4, 7, 2, 3, 1] : Fin 8 → Fin 8) (![1, 7, 5, 6, 3, 2, 0, 4] i) = i := by decide
  unfold cnt
  refine Finset.card_nbij' (fun x => (![6, 0, 5, 4, 7, 2, 3, 1] x.1, (1 : Fin 3))) (fun x => (![1, 7, 5, 6, 3, 2, 0, 4] x.1, (0 : Fin 3))) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    rw [h2, R8_pts] at h1
    exact ⟨by rw [R8_pts, ← key x.1]; exact h1, trivial⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    rw [h2, R8_pts] at h1
    exact ⟨by rw [R8_pts, ← key' x.1]; exact h1, trivial⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
    exact Prod.ext (inv1 x.1) hx.2.symm
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
    exact Prod.ext (inv2 x.1) hx.2.symm

theorem R8_slen2 : slen R8 2 = 2 := by
  show dist ((T 0).pts 0) ((T 0).pts 1) = 2
  rw [T_pts, T_pts]
  refine (pow_left_inj₀ dist_nonneg zero_le_two two_ne_zero).mp ?_
  unfold tbl; rw [dsq]; (simp [co] <;> norm_num)
theorem R8_slen0 : slen R8 0 = Real.sqrt 2 := by
  show dist ((T 0).pts 1) ((T 0).pts 2) = Real.sqrt 2
  rw [T_pts, T_pts]
  refine (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg 2) two_ne_zero).mp ?_
  unfold tbl; rw [dsq, Real.sq_sqrt (by norm_num)]; (simp [co] <;> norm_num)
theorem R8_slen1 : slen R8 1 = Real.sqrt 2 := by
  show dist ((T 0).pts 2) ((T 0).pts 0) = Real.sqrt 2
  rw [T_pts, T_pts]
  refine (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg 2) two_ne_zero).mp ?_
  unfold tbl; rw [dsq, Real.sq_sqrt (by norm_num)]; (simp [co] <;> norm_num)

theorem R8_notComb : NotComb (slen R8 2) (slen R8 0) (slen R8 1) := by
  rw [R8_slen0, R8_slen1, R8_slen2]
  intro r p q hr h
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hpq : ((p : ℝ) + q) ≠ 0 := by
    intro h0
    have : (p : ℝ) * Real.sqrt 2 + q * Real.sqrt 2 = 0 := by rw [← add_mul, h0, zero_mul]
    rw [this] at h; linarith
  apply irrational_sqrt_two
  refine ⟨((2 * r : ℕ) : ℚ) / ((p + q : ℕ) : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff hpq]; linarith

/-- counts at the interior bottom vertex `(2,0)`. -/
theorem R8_cnt_mid (l : Fin 3) : cnt R8 id8 (mkPt 2 0) l = 1 := by
  classical
  have char : ∀ (i : Fin 8) (k : Fin 3), tbl i k = mkPt 2 0 ↔ (i = 1 ∧ k = 0) ∨ (i = 0 ∧ k = 1) ∨ (i = 2 ∧ k = 2) := by
    intro i k
    have e : tbl i k = mkPt 2 0 ↔ (co i k).1 = 2 ∧ (co i k).2 = 0 := by
      constructor
      · intro h
        have a := congrArg (fun p : Plane => p 0) h
        have b := congrArg (fun p : Plane => p 1) h
        simp [tbl, mkPt] at a b
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩; unfold tbl; rw [a, b]
    rw [e]
    fin_cases i <;> fin_cases k <;> (simp [co] <;> norm_num) <;> decide
  have : (Finset.univ.filter (fun p : Fin 8 × Fin 3 => (R8.tile p.1).pts p.2 = mkPt 2 0 ∧ id8 p.1 p.2 = l)) = {(![1, 0, 2] l, l)} := by
    ext ⟨i, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Equiv.Perm.coe_one, id_eq, Prod.mk.injEq, R8_pts, char]
    constructor
    · rintro ⟨h, rfl⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      fin_cases k
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  unfold cnt
  rw [this, Finset.card_singleton]

theorem PR_v0 : PR.v 0 = mkPt 0 0 := rfl
theorem PR_v1 : PR.v (0 + 1) = mkPt 4 0 := rfl

theorem R8_hnormal : ∀ V : Plane, (∃ j k, (R8.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • PR.v 0 + t • PR.v (0 + 1)) →
    cnt R8 id8 V 0 = cnt R8 id8 V 1 ∧ cnt R8 id8 V 0 = cnt R8 id8 V 2 := by
  intro V ⟨j, k, hjk⟩ ⟨t, ht0, ht1, hV⟩
  have hx : V 0 = t * 4 := by rw [hV, PR_v0, PR_v1]; simp [mkPt]
  have hy : V 1 = 0 := by rw [hV, PR_v0, PR_v1]; simp [mkPt]
  rw [R8_pts] at hjk
  have a : (co j k).1 = t * 4 := by rw [← hx, ← hjk]; simp [tbl, mkPt]
  have b : (co j k).2 = 0 := by rw [← hy, ← hjk]; simp [tbl, mkPt]
  have h2 : (co j k).1 = 2 := by
    have : ∀ (j : Fin 8) (k : Fin 3), (co j k).2 = 0 → (co j k).1 = 0 ∨ (co j k).1 = 2 ∨ (co j k).1 = 4 := by
      intro j k; fin_cases j <;> fin_cases k <;> (simp [co] <;> norm_num)
    rcases this j k b with h | h | h
    · rw [h] at a; linarith
    · exact h
    · rw [h] at a; linarith
  have hm : V = mkPt 2 0 := by rw [← hjk]; unfold tbl; rw [h2, b]
  rw [hm, R8_cnt_mid, R8_cnt_mid, R8_cnt_mid]
  exact ⟨rfl, rfl⟩

theorem mid_is_interior_vertex : (∃ j k, (R8.tile j).pts k = mkPt 2 0) ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ mkPt 2 0 = (1 - t) • PR.v 0 + t • PR.v (0 + 1) := by
  refine ⟨⟨0, 1, by rw [R8_pts]; rfl⟩, 1 / 2, by norm_num, by norm_num, ?_⟩
  rw [PR_v0, PR_v1]; ext n; fin_cases n <;> simp [mkPt] <;> norm_num

theorem mem_side {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 4) : mkPt x 0 ∈ PR.sideSet 0 := by
  refine ⟨1 - x / 4, x / 4, by linarith, by linarith, by ring, ?_⟩
  rw [PR_v0, PR_v1]; ext n; fin_cases n <;> simp [mkPt]

theorem PR_e0 : toV2 (PR.e 0) = (4, 0) := by
  unfold ConvPoly.e; rw [PR_v0, PR_v1]; simp [toV2, mkPt]

theorem supp (i : Fin 8) (x : ℝ) (h0 : 0 ≤ x) (h1 : x + 2 ≤ 4) (c0 : co i 0 = (x, 0)) (c1 : co i 1 = (x + 2, 0)) (c2 : co i 2 = (x + 1, 1)) :
    Wk77.Supported R8.toRegionDissection PR 0 i (mkPt x 0) (mkPt (x + 2) 0) := by
  have p0 : (R8.tile i).pts 0 = mkPt x 0 := by rw [R8_pts]; unfold tbl; rw [c0]
  have p1 : (R8.tile i).pts 1 = mkPt (x + 2) 0 := by rw [R8_pts]; unfold tbl; rw [c1]
  have p2 : (R8.tile i).pts 2 = mkPt (x + 1) 1 := by rw [R8_pts]; unfold tbl; rw [c2]
  refine ⟨⟨0, 1, 2, p0, p1, by decide, by decide, by decide, ?_, ?_⟩, mem_side h0 (by linarith), mem_side (by linarith) h1⟩
  · rw [PR_e0]
    have : toV2 (mkPt (x + 2) 0 - mkPt x 0) = (2, 0) := by simp [toV2, mkPt]
    rw [this]
    refine ⟨by unfold crs; norm_num, by unfold dt; norm_num⟩
  · rw [PR_e0]
    show 0 < crs (4, 0) (toV2 ((R8.tile i).pts 2 - mkPt x 0))
    rw [p2]
    simp [crs, toV2, mkPt]

theorem supp0 : Wk77.Supported R8.toRegionDissection PR 0 0 (mkPt 0 0) (mkPt (0 + 2) 0) :=
  supp 0 0 le_rfl (by norm_num) rfl (by simp [co]) (by simp [co])

theorem supp1 : Wk77.Supported R8.toRegionDissection PR 0 1 (mkPt 2 0) (mkPt (2 + 2) 0) :=
  supp 1 2 (by norm_num) (by norm_num) rfl (by (simp [co] <;> norm_num)) (by (simp [co] <;> norm_num))

theorem ty0 : TyAt R8 id8 0 (mkPt 0 0) 0 ∧ TyAt R8 id8 0 (mkPt (0 + 2) 0) 1 := by
  constructor
  · intro k hk
    rw [R8_pts] at hk
    have a := congrArg (fun p : Plane => p 0) hk
    have b := congrArg (fun p : Plane => p 1) hk
    fin_cases k <;> simp [tbl, mkPt, co] at a b ⊢
  · intro k hk
    rw [R8_pts] at hk
    have a := congrArg (fun p : Plane => p 0) hk
    have b := congrArg (fun p : Plane => p 1) hk
    fin_cases k <;> simp [tbl, mkPt, co] at a b ⊢

/-- **Witness for Lemma 4.4 (i), (ii)** with an interior normal vertex on the side: two supported tiles differ by the nonzero translation `(2,0)`; the side has length `m c`. -/
theorem lemma44_interior_witness :
    ((cnt R8 id8 (PR.v 0) 2 = 0 ∧ 1 ≤ cnt R8 id8 (PR.v 0) 0) ∨ (cnt R8 id8 (PR.v (0 + 1)) 2 = 0 ∧ 1 ≤ cnt R8 id8 (PR.v (0 + 1)) 0)) ∧
    (R8.tile 1).carrier = (fun x => x + (mkPt 2 0 - mkPt 0 0)) '' (R8.tile 0).carrier ∧
    (mkPt 2 0 - mkPt 0 0 : Plane) ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ PR.side 0 = m * slen R8 2 := by
  have h2 := Wk77.lemma44_ii_supported R8 PR R8_region id8 R8_hidx R8_hidxA R8_regc R8_notComb 0 R8_hnormal supp0 (a := 0) (b := 1)
    (Or.inl ⟨rfl, rfl⟩) ty0.1 ty0.2
  refine ⟨Wk30L43C.lemma44_i_poly_print R8 PR R8_region id8 R8_hidx R8_hidxA R8_regc R8_notComb 0 R8_hnormal,
    (h2.1 _ _ _ supp1).2, ?_, h2.2⟩
  intro h
  rw [sub_eq_zero] at h
  have := congrArg (fun p : Plane => p 0) h
  simp [mkPt] at this

/-- **Negative control**: the inverted triangle (tile `2`) meets the bottom side in one vertex only and is not supported by it. -/
theorem not_supported_tile2 : ¬ Wk77.SupportedBy R8.toRegionDissection PR 0 2 := by
  rintro ⟨U, V, ⟨k, f, g, hk, hf, hfk, -⟩, hU, hV⟩
  have side_y : ∀ Z ∈ PR.sideSet 0, Z 1 = 0 := by
    intro Z hZ
    obtain ⟨a, b, -, -, -, rfl⟩ := hZ
    rw [PR_v0, PR_v1]; simp [mkPt]
  have only : ∀ m : Fin 3, (R8.tile 2).pts m 1 = 0 → m = 2 := by
    intro m hm
    rw [R8_pts] at hm
    fin_cases m <;> simp [tbl, mkPt, co] at hm ⊢
  have e1 := only k (by rw [hk]; exact side_y U hU)
  have e2 := only f (by rw [hf]; exact side_y V hV)
  exact hfk (e2.trans e1.symm)

end Wk77E
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Wk77E.lemma44_interior_witness
#print axioms Erdos634.Draft.LaczFormal.RG.Wk77E.not_supported_tile2
