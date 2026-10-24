import Erdos634.Draft.LaczFormal1990F6b

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F6c: Lemma 3 and the abscissa half of Theorems 1/2

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3, Theorems 1 and 2; DCG 48 (2012), Lemma 3.9);
Beeson-Zhang for the use made of it.  Formalization debt, not progress on the /goal outcomes.

* `lemma3_geometry`: **Lemma 3** for an arbitrary `RegionDissection` of a convex region into triangles whose non-vertical sides
  have slopes in a subfield `F` (`SlopeIn`): for every abscissa `x1` of a vertex with vertex abscissas below and above it,
  `Balance F X x1`, `X = absc R`.  (The hypotheses of the printed Lemma 3 on convex angles of `P` are automatic for convex `P`;
  `RegionDissection` has interiors disjoint and covers the region exactly.)
* `abscissas_in_field`: with `min X, max X ∈ F` every vertex abscissa lies in `F` (the first half of Theorem 2; combines
  `lemma3_geometry` with `coords_in_field_of_balance`).
-/

namespace Erdos634.Laczkovich.L1990F6c

open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990F2 Erdos634.Laczkovich.L1990F3 Erdos634.Laczkovich.L1990F5 Erdos634.Laczkovich.L1990F6b
open Erdos634.Laczkovich.L1990A (Balance coords_in_field_of_balance)

/-- the same dissection with every tile's vertices sorted by abscissa. -/
noncomputable def sortedDissection {N : ℕ} (R : RegionDissection N) : RegionDissection N where
  region := R.region
  tile i := reindexTri (R.tile i) (Classical.choose (exists_sorted (R.tile i)))
  covers := by
    have : ∀ i, (reindexTri (R.tile i) (Classical.choose (exists_sorted (R.tile i)))).carrier = (R.tile i).carrier :=
      fun i => carrier_reindexTri _ _
    simp only [this]
    exact R.covers
  interiors_disjoint := by
    intro i j hij
    have : ∀ i, (reindexTri (R.tile i) (Classical.choose (exists_sorted (R.tile i)))).carrier = (R.tile i).carrier :=
      fun i => carrier_reindexTri _ _
    simp only [this]
    exact R.interiors_disjoint hij

theorem sorted_tile_sorted {N : ℕ} (R : RegionDissection N) (i : Fin N) :
    px ((sortedDissection R).tile i) 0 ≤ px ((sortedDissection R).tile i) 1 ∧
      px ((sortedDissection R).tile i) 1 ≤ px ((sortedDissection R).tile i) 2 :=
  Classical.choose_spec (exists_sorted (R.tile i))

theorem absc_sorted {N : ℕ} (R : RegionDissection N) : absc (sortedDissection R) = absc R := by
  ext x
  rw [mem_absc_iff, mem_absc_iff]
  constructor
  · rintro ⟨i, k, h⟩
    exact ⟨i, Classical.choose (exists_sorted (R.tile i)) k, h⟩
  · rintro ⟨i, k, h⟩
    refine ⟨i, (Classical.choose (exists_sorted (R.tile i))).symm k, ?_⟩
    show px (reindexTri (R.tile i) (Classical.choose (exists_sorted (R.tile i)))) _ = x
    simpa [px, reindexTri_pts] using h

theorem slopeIn_sorted {N : ℕ} (R : RegionDissection N) (F : Subfield ℝ) (hF : ∀ i, SlopeIn F (R.tile i)) (i : Fin N) :
    SlopeIn F ((sortedDissection R).tile i) := by
  intro j k hjk
  exact hF i _ _ hjk

/-- **Lemma 3 of Laczkovich (1990), for region dissections.** -/
theorem lemma3_geometry {N : ℕ} (R : RegionDissection N) (hconv : Convex ℝ R.region) (F : Subfield ℝ)
    (hF : ∀ i, SlopeIn F (R.tile i)) {x1 : ℝ} (hx1 : x1 ∈ absc R) (hlo : ∃ y ∈ absc R, y < x1)
    (hhi : ∃ z ∈ absc R, x1 < z) : Balance F (absc R) x1 := by
  have h := lemma3_sorted (sortedDissection R) (sorted_tile_sorted R) hconv F (slopeIn_sorted R F hF)
    (by rw [absc_sorted]; exact hx1) (by rw [absc_sorted]; exact hlo) (by rw [absc_sorted]; exact hhi)
  rw [absc_sorted] at h
  exact h

/-- `min X < x1 < max X` form. -/
theorem lemma3_geometry' {N : ℕ} (R : RegionDissection N) (hconv : Convex ℝ R.region) (F : Subfield ℝ)
    (hF : ∀ i, SlopeIn F (R.tile i)) (hne : (absc R).Nonempty) {x1 : ℝ} (hx1 : x1 ∈ absc R)
    (h1 : (absc R).min' hne < x1) (h2 : x1 < (absc R).max' hne) : Balance F (absc R) x1 :=
  lemma3_geometry R hconv F hF hx1 ⟨_, Finset.min'_mem _ hne, h1⟩ ⟨_, Finset.max'_mem _ hne, h2⟩

/-- **Theorem 2 (abscissas), from the geometry.** -/
theorem abscissas_in_field {N : ℕ} (R : RegionDissection N) (hconv : Convex ℝ R.region) (F : Subfield ℝ)
    (hF : ∀ i, SlopeIn F (R.tile i)) (hne : (absc R).Nonempty)
    (h0 : (absc R).min' hne ∈ F) (hp : (absc R).max' hne ∈ F) : ∀ x ∈ absc R, x ∈ F :=
  coords_in_field_of_balance F (absc R) _ _ (Finset.min'_mem _ hne) (Finset.max'_mem _ hne)
    (fun x hx => Finset.min'_le _ x hx) (fun x hx => Finset.le_max' _ x hx) h0 hp
    (fun x hx h1 h2 => lemma3_geometry' R hconv F hF hne hx h1 h2)

end Erdos634.Laczkovich.L1990F6c
