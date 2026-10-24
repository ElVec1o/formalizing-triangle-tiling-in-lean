import Erdos634.Draft.LaczPathParityC32
import Erdos634.Draft.LaczFormalGraphWit

/-!
# Path parity, D1: a REAL witness for `dualBipartite_of_interiorFansEven` (NOTE, UNAUDITED)
Credit: Michael Beeson (Lemma 12), Laczkovich (DCG 48 (2012)), Beeson-Zhang.  Formalization debt, not progress on /goal.

The triangle `A=(0,0), B=(6,0), C=(0,6)` is cut from its centroid `G=(2,2)` into three triangles (`centroid_split`), and the tile `BCG`
is halved at the midpoint `M=(3,3)` of `BC` (`halve_split`).  The result is a `Dissection 4` with ONE interior tiling vertex `G`, at which
FOUR tiles meet (even).  `InteriorFansEven` is proved for real (all five tiling vertices `A,B,C,M,G` examined; the four boundary ones are
not interior, `G` has `card (AtV D G) = 4`), and `dualBipartite_of_interiorFansEven` yields `DualBipartite`.

`dualBipartite_lemma12` (C32) stays WITHOUT a witness: it needs a `CongruentDissection` with `3 alpha + 2 beta = pi`, `alpha/pi` irrational
and the three-alpha data; no such tiling is known (it is the open regime of Beeson's theorem), so its hypothesis block is not known to be
satisfiable.  Only the general theorem `dualBipartite_of_interiorFansEven`, through which it factors, is witnessed here.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityD

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.CentroidSplit Erdos634.Draft.LaczFormal Erdos634.Draft.LaczFormal.Graph
  Erdos634.Draft.LaczPathParityB Erdos634.Draft.LaczPathParityC

theorem dTa : det3 0 0 6 0 0 6 ≠ 0 := by unfold det3; norm_num
theorem dT0 : det3 0 0 6 0 2 2 ≠ 0 := by unfold det3; norm_num
theorem dT1 : det3 6 0 0 6 2 2 ≠ 0 := by unfold det3; norm_num
theorem dT2 : det3 0 6 0 0 2 2 ≠ 0 := by unfold det3; norm_num
theorem dT1a : det3 6 0 3 3 2 2 ≠ 0 := by unfold det3; norm_num
theorem dT1b : det3 0 6 3 3 2 2 ≠ 0 := by unfold det3; norm_num

noncomputable abbrev TT : Tri := mkTri 0 0 6 0 0 6 dTa
noncomputable abbrev S0 : Tri := mkTri 0 0 6 0 2 2 dT0
noncomputable abbrev S1 : Tri := mkTri 6 0 0 6 2 2 dT1
noncomputable abbrev S2 : Tri := mkTri 0 6 0 0 2 2 dT2
noncomputable abbrev S1a : Tri := mkTri 6 0 3 3 2 2 dT1a
noncomputable abbrev S1b : Tri := mkTri 0 6 3 3 2 2 dT1b

theorem G_TT : G TT = mkPt 2 2 := by
  unfold G
  ext i; fin_cases i <;> simp [TT, mkTri, mkPt_zero, mkPt_one] <;> norm_num

theorem Mid_S1 : Mid S1 = mkPt 3 3 := by
  unfold Mid
  ext i; fin_cases i <;> simp [S1, mkTri, mkPt_zero, mkPt_one] <;> norm_num

/-- the explicit 4-tile dissection: centroid split, with `BCG` halved. -/
theorem exists_D4 :
    ∃ D : Dissection 4, D.target = TT ∧ D.tile 0 = S0 ∧ D.tile 1 = S1a ∧ D.tile 2 = S1b ∧ D.tile 3 = S2 := by
  obtain ⟨hcov, h01, h12, h02⟩ := centroid_split TT S0 S1 S2
    (by show mkPt (0 : ℝ) 0 = mkPt 0 0; rfl) (by show mkPt (6 : ℝ) 0 = mkPt 6 0; rfl)
    (by rw [G_TT]; rfl)
    (by show mkPt (6 : ℝ) 0 = mkPt 6 0; rfl) (by show mkPt (0 : ℝ) 6 = mkPt 0 6; rfl)
    (by rw [G_TT]; rfl)
    (by show mkPt (0 : ℝ) 6 = mkPt 0 6; rfl) (by show mkPt (0 : ℝ) 0 = mkPt 0 0; rfl)
    (by rw [G_TT]; rfl)
  obtain ⟨hh, hab⟩ := halve_split S1 S1a S1b
    (by show mkPt (6 : ℝ) 0 = mkPt 6 0; rfl) (by rw [Mid_S1]; rfl) (by show mkPt (2 : ℝ) 2 = mkPt 2 2; rfl)
    (by show mkPt (0 : ℝ) 6 = mkPt 0 6; rfl) (by rw [Mid_S1]; rfl) (by show mkPt (2 : ℝ) 2 = mkPt 2 2; rfl)
  have sa : S1a.carrier ⊆ S1.carrier := hh ▸ Set.subset_union_left
  have sb : S1b.carrier ⊆ S1.carrier := hh ▸ Set.subset_union_right
  have ia := interior_mono sa
  have ib := interior_mono sb
  refine ⟨⟨TT, ![S0, S1a, S1b, S2], ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← hcov, ← hh]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr (Or.inl hi))
      · exact Or.inl (Or.inr (Or.inr hi))
      · exact Or.inr hi
    · rintro ((h | (h | h)) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact Disjoint.mono_right ia h01 | exact (Disjoint.mono_right ia h01).symm
      | exact Disjoint.mono_right ib h01 | exact (Disjoint.mono_right ib h01).symm
      | exact Disjoint.mono_left ia h12 | exact (Disjoint.mono_left ia h12).symm
      | exact Disjoint.mono_left ib h12 | exact (Disjoint.mono_left ib h12).symm
      | exact h02 | exact h02.symm
      | exact hab | exact hab.symm

/-- the only tiling vertex of `D4` in the interior of the target is the centroid. -/
theorem interior_vertex_eq_G (D : Dissection 4) (hT : D.target = TT) (h0 : D.tile 0 = S0) (h1 : D.tile 1 = S1a)
    (h2 : D.tile 2 = S1b) (h3 : D.tile 3 = S2) (V : Plane) (hV : V ∈ interior D.target.carrier)
    (hvert : ∃ i k, (D.tile i).pts k = V) : V = mkPt 2 2 := by
  rw [hT] at hV
  have hc := (TT.mem_interior_iff_coord_pos V).1 hV
  have hcp : ∀ i j, TT.basis.coord i (TT.pts j) = if i = j then 1 else 0 := coord_pts TT
  have hM : TT.basis.coord 0 (mkPt 3 3) = 0 := by
    have := Erdos634.Subdivision.Tri.coord_eq_of_combo TT (mkPt 3 3) ![0, 1 / 2, 1 / 2] (by simp; norm_num)
      (by ext i; fin_cases i <;> simp [TT, mkTri, mkPt_zero, mkPt_one] <;> norm_num) 0
    simpa using this
  have ht : ∀ i, D.tile i = (![S0, S1a, S1b, S2] : Fin 4 → Tri) i := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨i, k, hik⟩ := hvert
  have hpts : V ∈ ({TT.pts 0, TT.pts 1, TT.pts 2, mkPt 3 3, mkPt 2 2} : Set Plane) := by
    rw [← hik, ht]
    fin_cases i <;> fin_cases k <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hpts with h | h | h | h | h
  · exfalso; have := hc 1; rw [h, hcp] at this; simp at this
  · exfalso; have := hc 0; rw [h, hcp] at this; simp at this
  · exfalso; have := hc 0; rw [h, hcp] at this; simp at this
  · exfalso; have := hc 0; rw [h, hM] at this; exact lt_irrefl _ this
  · exact h

/-- `InteriorFansEven` for the 4-tile dissection, proved for real: the interior vertex `G` carries all four tiles. -/
theorem interiorFansEven_D4 (D : Dissection 4) (hT : D.target = TT) (h0 : D.tile 0 = S0) (h1 : D.tile 1 = S1a)
    (h2 : D.tile 2 = S1b) (h3 : D.tile 3 = S2) : InteriorFansEven D := by
  intro V hV hvert
  have hVG := interior_vertex_eq_G D hT h0 h1 h2 h3 V hV hvert
  have ht : ∀ i, D.tile i = (![S0, S1a, S1b, S2] : Fin 4 → Tri) i := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hall : ∀ i : Fin 4, V ∈ (D.tile i).carrier := by
    intro i
    rw [hVG, ht]
    fin_cases i
    · exact subset_convexHull ℝ _ ⟨2, rfl⟩
    · exact subset_convexHull ℝ _ ⟨2, rfl⟩
    · exact subset_convexHull ℝ _ ⟨2, rfl⟩
    · exact subset_convexHull ℝ _ ⟨2, rfl⟩
  have hcard : Fintype.card (AtV D V) = 4 := by
    unfold AtV
    rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun i _ => hall i)]
    simp
  rw [hcard]; decide

/-- **Real witness of `dualBipartite_of_interiorFansEven`**: a genuine `Dissection 4` of a triangle, with an interior tiling vertex
(four tiles), satisfies every hypothesis, and its dual graph is bipartite. -/
theorem dualBipartite_of_interiorFansEven_witness :
    ∃ D : Dissection 4, (∃ V : Plane, V ∈ interior D.target.carrier ∧ (∃ i k, (D.tile i).pts k = V) ∧
      Fintype.card (AtV D V) = 4) ∧ InteriorFansEven D ∧ DualBipartite D := by
  obtain ⟨D, hT, h0, h1, h2, h3⟩ := exists_D4
  have hF := interiorFansEven_D4 D hT h0 h1 h2 h3
  have hV : mkPt 2 2 ∈ interior D.target.carrier := by
    rw [hT, ← G_TT]
    exact (TT.mem_interior_iff_coord_pos _).mpr (fun k => by rw [coord_G]; norm_num)
  have hvert : ∃ i k, (D.tile i).pts k = mkPt 2 2 := ⟨0, 2, by rw [h0]; rfl⟩
  refine ⟨D, ⟨mkPt 2 2, hV, hvert, ?_⟩, hF, dualBipartite_of_interiorFansEven D hF⟩
  have := hF (mkPt 2 2) hV hvert
  have ht : ∀ i, D.tile i = (![S0, S1a, S1b, S2] : Fin 4 → Tri) i := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hall : ∀ i : Fin 4, mkPt 2 2 ∈ (D.tile i).carrier := by
    intro i
    rw [ht]
    fin_cases i <;> exact subset_convexHull ℝ _ ⟨2, rfl⟩
  unfold AtV
  rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun i _ => hall i)]
  simp

end Erdos634.Draft.LaczPathParityD

#print axioms Erdos634.Draft.LaczPathParityD.dualBipartite_of_interiorFansEven_witness
