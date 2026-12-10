import Mathlib
import Erdos634.Draft.L1990LocA

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3 for non-convex P -- leaf LocC: finite minima and the stable part of the line

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

Step 4 of `internal working notes`.
`fin_min`, `sep_finite`: positive minima over a finite set of reals.
`stable_part`: for a closed `Z` and a compact set `K` of ordinates such that the points `(x1, y)`, `y ∈ K`, miss `frontier Z`, there is `δ > 0` with
`(x1 + h, y) ∈ Z ↔ (x1, y) ∈ Z` for all `y ∈ K`, `|h| < δ` (a tube lemma).
-/

namespace Erdos634.Laczkovich.L1990Loc

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990F3

theorem fin_min {T : Set ℝ} (hT : T.Finite) (f : ℝ → ℝ) (hf : ∀ a ∈ T, 0 < f a) : ∃ m : ℝ, 0 < m ∧ ∀ a ∈ T, m ≤ f a := by
  classical
  by_cases hne : hT.toFinset.Nonempty
  · obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image hT.toFinset f hne
    refine ⟨f a0, hf a0 (hT.mem_toFinset.1 ha0), fun a ha => hmin a (hT.mem_toFinset.2 ha)⟩
  · refine ⟨1, one_pos, fun a ha => ?_⟩
    exact absurd ⟨a, hT.mem_toFinset.2 ha⟩ hne

theorem sep_finite {T : Set ℝ} (hT : T.Finite) (a : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ T, t ≠ a → ρ ≤ |a - t| := by
  obtain ⟨m, hm, hmin⟩ := fin_min (hT.diff (s := T) (t := {a})) (fun t => |a - t|) (fun t ht => by
    have : t ≠ a := fun h => ht.2 h
    exact abs_pos.2 (sub_ne_zero.2 (Ne.symm this)))
  exact ⟨m, hm, fun t ht hta => hmin t ⟨ht, hta⟩⟩

theorem stable_part {Z : Set Plane} (hZ : IsClosed Z) {K : Set ℝ} (hK : IsCompact K) (x1 : ℝ)
    (hKfr : ∀ y ∈ K, mkPt x1 y ∉ frontier Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ → ∀ y ∈ K, (mkPt (x1 + h) y ∈ Z ↔ mkPt x1 y ∈ Z) := by
  have hcont := continuous_mkPt_right x1
  set K1 : Set ℝ := K ∩ {y | mkPt x1 y ∈ Z} with hK1
  set K2 : Set ℝ := K ∩ {y | mkPt x1 y ∈ closure Zᶜ} with hK2
  have c1 : IsCompact K1 := hK.inter_right (hZ.preimage hcont)
  have c2 : IsCompact K2 := hK.inter_right (isClosed_closure.preimage hcont)
  have s1 : (fun y => mkPt x1 y) '' K1 ⊆ interior Z := by
    rintro _ ⟨y, ⟨hy, hyZ⟩, rfl⟩
    by_contra hi
    exact hKfr y hy ⟨hZ.closure_eq.symm ▸ hyZ, hi⟩
  have s2 : (fun y => mkPt x1 y) '' K2 ⊆ Zᶜ := by
    rintro _ ⟨y, ⟨hy, hyc⟩, rfl⟩ hyZ
    have hnint : mkPt x1 y ∉ interior Z := by
      rw [closure_compl] at hyc
      exact hyc
    exact hKfr y hy ⟨subset_closure hyZ, hnint⟩
  obtain ⟨δ1, hδ1, t1⟩ := (c1.image hcont).exists_cthickening_subset_open isOpen_interior s1
  obtain ⟨δ2, hδ2, t2⟩ := (c2.image hcont).exists_cthickening_subset_open hZ.isOpen_compl s2
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun h hh y hy => ?_⟩
  have hd : dist (mkPt (x1 + h) y) (mkPt x1 y) ≤ |h| := by
    have := dist_mkPt_le (x1 + h) y x1 y
    simpa using this
  by_cases hyZ : mkPt x1 y ∈ Z
  · have hmem : mkPt (x1 + h) y ∈ Metric.cthickening δ1 ((fun y => mkPt x1 y) '' K1) :=
      Metric.mem_cthickening_of_dist_le _ (mkPt x1 y) δ1 _ ⟨y, ⟨hy, hyZ⟩, rfl⟩
        (hd.trans ((lt_of_lt_of_le hh (min_le_left _ _)).le))
    exact ⟨fun _ => hyZ, fun _ => interior_subset (t1 hmem)⟩
  · have hmem : mkPt (x1 + h) y ∈ Metric.cthickening δ2 ((fun y => mkPt x1 y) '' K2) :=
      Metric.mem_cthickening_of_dist_le _ (mkPt x1 y) δ2 _ ⟨y, ⟨hy, subset_closure hyZ⟩, rfl⟩
        (hd.trans ((lt_of_lt_of_le hh (min_le_right _ _)).le))
    exact ⟨fun h' => absurd h' (t2 hmem), fun h' => absurd h' hyZ⟩

end Erdos634.Laczkovich.L1990Loc

#print axioms Erdos634.Laczkovich.L1990Loc.stable_part
