import Erdos634.Draft.LaczFormal1990F2

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F3: sections of a dissection, sum of lengths

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3; DCG 48 (2012), Lemma 3.9).

For a region dissection with tiles whose vertices are sorted by abscissa (`Sorted`), and `x` not an abscissa of a vertex
of any tile: the vertical section of the region has length `∑ tileLen (tile i) x` (`sum_sections`), because the sections of
two tiles are closed intervals whose open interiors lie in the tile interiors (disjoint).
-/

namespace Erdos634.Laczkovich.L1990F3

open MeasureTheory Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990F1 Erdos634.Laczkovich.L1990F2

/-- the vertical section of a planar set at abscissa `x`. -/
def secSet (A : Set Plane) (x : ℝ) : Set ℝ := {y | mkPt x y ∈ A}

/-- length of the section. -/
noncomputable def Lsec (A : Set Plane) (x : ℝ) : ℝ := (volume (secSet A x)).toReal

theorem continuous_mkPt_right (x : ℝ) : Continuous (fun y : ℝ => mkPt x y) := by
  unfold mkPt
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_id

theorem isClosed_secSet (T : Tri) (x : ℝ) : IsClosed (secSet T.carrier x) :=
  T.isCompact.isClosed.preimage (continuous_mkPt_right x)

/-- the length of the section of a sorted tile (away from the vertex abscissas). -/
noncomputable def tileLen (T : Tri) (x : ℝ) : ℝ :=
  if px T 0 < x ∧ x < px T 2 then tent (px T 0) (px T 1) (px T 2) (|DT T| / (px T 2 - px T 0)) x else 0

/-- **Cases for the section of a sorted tile at a non-vertex abscissa.** -/
theorem secSet_tile_cases (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) {x : ℝ}
    (hx : ∀ k, px T k ≠ x) :
    (secSet T.carrier x = ∅ ∧ tileLen T x = 0) ∨
      ∃ lo hi : ℝ, lo < hi ∧ secSet T.carrier x = Set.Icc lo hi ∧
        (∀ y, lo < y → y < hi → mkPt x y ∈ interior T.carrier) ∧ tileLen T x = hi - lo := by
  by_cases hin : px T 0 < x ∧ x < px T 2
  · right
    obtain ⟨lo, hi, hlt, hiff, hstr, hlen⟩ := sec_tile T h01 h12 hin.1 hin.2 (fun h => hx 1 h.symm)
    refine ⟨lo, hi, hlt, ?_, hstr, ?_⟩
    · ext y; simp only [secSet, Set.mem_setOf_eq, Set.mem_Icc]; exact hiff y
    · unfold tileLen; rw [if_pos hin]; exact hlen.symm
  · left
    have hout : x < px T 0 ∨ px T 2 < x := by
      by_contra hc
      push_neg at hc
      apply hin
      refine ⟨lt_of_le_of_ne hc.1 (hx 0), lt_of_le_of_ne hc.2 (fun h => hx 2 h.symm)⟩
    refine ⟨?_, ?_⟩
    · ext y; simp only [secSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact sec_tile_empty T h01 h12 hout y
    · unfold tileLen; rw [if_neg hin]

theorem tileLen_nonneg (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) {x : ℝ}
    (hx : ∀ k, px T k ≠ x) : 0 ≤ tileLen T x := by
  rcases secSet_tile_cases T h01 h12 hx with ⟨_, h⟩ | ⟨lo, hi, hlt, _, _, h⟩
  · rw [h]
  · rw [h]; linarith

theorem volume_secSet_tile (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) {x : ℝ}
    (hx : ∀ k, px T k ≠ x) : volume (secSet T.carrier x) = ENNReal.ofReal (tileLen T x) := by
  rcases secSet_tile_cases T h01 h12 hx with ⟨h1, h2⟩ | ⟨lo, hi, hlt, h1, _, h2⟩
  · rw [h1, h2]; simp
  · rw [h1, h2, Real.volume_Icc]

/-- two intervals of sections of different tiles: the overlap is null. -/
theorem volume_inter_Icc_null {lo1 hi1 lo2 hi2 : ℝ} {A B : Set ℝ} (hA : A = Set.Icc lo1 hi1)
    (hB : B = Set.Icc lo2 hi2)
    (hno : ∀ y, lo1 < y → y < hi1 → lo2 < y → y < hi2 → False) : volume (A ∩ B) = 0 := by
  rw [hA, hB, Set.Icc_inter_Icc, Real.volume_Icc]
  by_contra hc
  have hlt : max lo1 lo2 < min hi1 hi2 := by
    by_contra h
    push_neg at h
    apply hc
    simp [h]
  set m := (max lo1 lo2 + min hi1 hi2) / 2 with hm
  have h1 : max lo1 lo2 < m := by rw [hm]; linarith
  have h2 : m < min hi1 hi2 := by rw [hm]; linarith
  exact hno m (lt_of_le_of_lt (le_max_left _ _) h1) (lt_of_lt_of_le h2 (min_le_left _ _))
    (lt_of_le_of_lt (le_max_right _ _) h1) (lt_of_lt_of_le h2 (min_le_right _ _))

/-- the abscissas of all vertices of all tiles. -/
noncomputable def absc {N : ℕ} (R : RegionDissection N) : Finset ℝ := by
  classical exact Finset.univ.image (fun q : Fin N × Fin 3 => (R.tile q.1).pts q.2 0)

theorem mem_absc {N : ℕ} (R : RegionDissection N) (i : Fin N) (k : Fin 3) : px (R.tile i) k ∈ absc R := by
  classical
  unfold absc
  exact Finset.mem_image.2 ⟨(i, k), Finset.mem_univ _, rfl⟩

theorem mem_absc_iff {N : ℕ} (R : RegionDissection N) (x : ℝ) :
    x ∈ absc R ↔ ∃ i k, px (R.tile i) k = x := by
  classical
  unfold absc
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, k⟩, _, h⟩; exact ⟨i, k, h⟩
  · rintro ⟨i, k, h⟩; exact ⟨(i, k), Finset.mem_univ _, h⟩

/-- **Sum of section lengths.** -/
theorem sum_sections {N : ℕ} (R : RegionDissection N)
    (hs : ∀ i, px (R.tile i) 0 ≤ px (R.tile i) 1 ∧ px (R.tile i) 1 ≤ px (R.tile i) 2) {x : ℝ}
    (hx : x ∉ absc R) : Lsec R.region x = ∑ i, tileLen (R.tile i) x := by
  have hxk : ∀ i k, px (R.tile i) k ≠ x := fun i k h => hx (h ▸ mem_absc R i k)
  have hU : secSet R.region x = ⋃ i ∈ (Finset.univ : Finset (Fin N)), secSet (R.tile i).carrier x := by
    ext y
    simp only [secSet, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    rw [← R.covers]
    simp only [Set.mem_iUnion]
  have hae : ∀ i j, i ≠ j →
      AEDisjoint volume (secSet (R.tile i).carrier x) (secSet (R.tile j).carrier x) := by
    intro i j hij
    show volume (secSet (R.tile i).carrier x ∩ secSet (R.tile j).carrier x) = 0
    rcases secSet_tile_cases (R.tile i) (hs i).1 (hs i).2 (hxk i) with ⟨h1, _⟩ | ⟨lo1, hi1, _, h1, hs1, _⟩
    · rw [h1]; simp
    rcases secSet_tile_cases (R.tile j) (hs j).1 (hs j).2 (hxk j) with ⟨h2, _⟩ | ⟨lo2, hi2, _, h2, hs2, _⟩
    · rw [h2]; simp
    refine volume_inter_Icc_null h1 h2 ?_
    intro y a b c d
    have := R.interiors_disjoint hij
    exact Set.disjoint_left.1 this (hs1 y a b) (hs2 y c d)
  have hvol : volume (secSet R.region x) = ∑ i, ENNReal.ofReal (tileLen (R.tile i) x) := by
    rw [hU, measure_biUnion_finset₀ (fun i _ j _ hij => hae i j hij)
      (fun i _ => (isClosed_secSet (R.tile i) x).measurableSet.nullMeasurableSet)]
    exact Finset.sum_congr rfl fun i _ => volume_secSet_tile (R.tile i) (hs i).1 (hs i).2 (hxk i)
  unfold Lsec
  rw [hvol, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ =>
    ENNReal.toReal_ofReal (tileLen_nonneg (R.tile i) (hs i).1 (hs i).2 (hxk i))

end Erdos634.Laczkovich.L1990F3
