import Mathlib
import Erdos634.Draft.L1990NC2A

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC2-B: affine sections from ordered affine graphs

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3 / Theorem 1), Beeson-Zhang.
-/

namespace Erdos634.Laczkovich.L1990NC2

open MeasureTheory Set Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990F3

theorem disjoint_gaps (g : ℕ → ℝ) {i j : ℕ} (h : g (i + 1) ≤ g j) :
    Disjoint (Ioo (g i) (g (i + 1))) (Ioo (g j) (g (j + 1))) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  linarith [hy1.2, hy2.1]

/-- **Strip lemma.**  If the frontier slices of the bounded set `Z` over the interval `I` lie on `n` strictly ordered affine
graphs, the vertical section length of `Z` is affine on `I`. -/
theorem lsec_affine_of_graphs (Z : Set Plane) {I : Set ℝ} (hI : I.OrdConnected) (n : ℕ) (α β : ℕ → ℝ) (R : ℝ)
    (hbd : ∀ p ∈ Z, |p 1| ≤ R)
    (hfr : ∀ x ∈ I, ∀ y, mkPt x y ∈ frontier Z → ∃ m < n, y = α m + β m * x)
    (hord : ∀ x ∈ I, ∀ m k, m < k → k < n → α m + β m * x < α k + β k * x) :
    ∃ A B : ℝ, ∀ x ∈ I, Lsec Z x = A + B * x := by
  classical
  rcases n with _ | k
  · refine ⟨0, 0, fun x hx => ?_⟩
    have hup := ray_up Z R hbd x (-1) (fun y _ h => by
      obtain ⟨m, hm, _⟩ := hfr x hx y h; omega)
    have hdn := ray_down Z R hbd x 1 (fun y _ h => by
      obtain ⟨m, hm, _⟩ := hfr x hx y h; omega)
    have : secSet Z x = ∅ := by
      ext y
      simp only [secSet, mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro hy
      rcases lt_or_ge y 1 with h | h
      · exact hdn y h hy
      · exact hup y (by linarith) hy
    simp [Lsec, this]
  · set g : ℕ → ℝ → ℝ := fun m x => α m + β m * x with hg
    have hle : ∀ x ∈ I, ∀ m k, m ≤ k → k < k + 1 + 0 → True := fun _ _ _ _ _ _ => trivial
    have hmono : ∀ x ∈ I, ∀ m j, m ≤ j → j < k + 1 → g m x ≤ g j x := by
      intro x hx m j hmj hj
      rcases hmj.eq_or_lt with h | h
      · rw [h]
      · exact (hord x hx m j h hj).le
    set S : Finset ℕ := (Finset.range k).filter (fun i => cell (g i) (g (i + 1)) I ⊆ Z) with hS
    have hcellfr : ∀ i < k, ∀ p ∈ cell (g i) (g (i + 1)) I, p ∉ frontier Z := by
      intro i hi p hp hpf
      obtain ⟨hp0, hp1, hp2⟩ := hp
      have := hfr (p 0) hp0 (p 1) (by rw [mkPt_eta]; exact hpf)
      obtain ⟨m, hm, hmy⟩ := this
      rcases le_or_gt m i with h | h
      · have := hmono (p 0) hp0 m i h (by omega)
        simp only [hg] at hp1 this
        linarith
      · have := hmono (p 0) hp0 (i + 1) m h (by omega)
        simp only [hg] at hp2 this
        linarith
    have hdich : ∀ i < k, cell (g i) (g (i + 1)) I ⊆ Z ∨ ∀ p ∈ cell (g i) (g (i + 1)) I, p ∉ Z :=
      fun i hi => cell_dich Z hI (α i) (β i) (α (i + 1)) (β (i + 1)) (hcellfr i hi)
    have hsup : ∀ x ∈ I, (⋃ i ∈ S, Ioo (g i x) (g (i + 1) x)) ⊆ secSet Z x := by
      intro x hx y hy
      simp only [mem_iUnion] at hy
      obtain ⟨i, hiS, hy⟩ := hy
      have hi := Finset.mem_filter.1 hiS
      exact hi.2 ⟨hx, hy.1, hy.2⟩
    have hsub : ∀ x ∈ I, secSet Z x ⊆
        (⋃ i ∈ S, Ioo (g i x) (g (i + 1) x)) ∪ (((Finset.range (k + 1)).image (fun m => g m x) : Finset ℝ) : Set ℝ) := by
      intro x hx y hy
      have hyZ : mkPt x y ∈ Z := hy
      by_cases hgr : ∃ m < k + 1, y = g m x
      · right
        obtain ⟨m, hm, rfl⟩ := hgr
        simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
        exact ⟨m, hm, rfl⟩
      · left
        push_neg at hgr
        have hfrx : ∀ y', mkPt x y' ∈ frontier Z → ∃ m < k + 1, y' = g m x := hfr x hx
        have hlo : g 0 x < y := by
          by_contra h
          have hlt : y < g 0 x := lt_of_le_of_ne (not_lt.1 h) (hgr 0 (by omega))
          have := ray_down Z R hbd x (g 0 x) (fun y' hy' hf => by
            obtain ⟨m, hm, rfl⟩ := hfrx y' hf
            have := hmono x hx 0 m (Nat.zero_le _) hm
            linarith) y hlt
          exact this hyZ
        have hhi : y < g k x := by
          by_contra h
          have hlt : g k x < y := lt_of_le_of_ne (not_lt.1 h) (fun e => hgr k (by omega) e.symm)
          have := ray_up Z R hbd x (g k x) (fun y' hy' hf => by
            obtain ⟨m, hm, rfl⟩ := hfrx y' hf
            have := hmono x hx m k (by omega) (by omega)
            linarith) y hlt
          exact this hyZ
        have hex : ∃ m, y < g m x := ⟨k, hhi⟩
        set m := Nat.find hex with hm
        have hmk : m ≤ k := Nat.find_min' hex hhi
        have hm0 : m ≠ 0 := by
          intro h0
          have := Nat.find_spec hex
          rw [← hm, h0] at this
          linarith
        obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
        have hik : i < k := by omega
        have hnot : ¬ y < g i x := Nat.find_min hex (by omega)
        have hgi : g i x < y := lt_of_le_of_ne (not_lt.1 hnot) (fun e => hgr i (by omega) e.symm)
        have hgi2 : y < g (i + 1) x := by
          have := Nat.find_spec hex
          rw [← hm, hi] at this
          exact this
        have hcell : mkPt x y ∈ cell (g i) (g (i + 1)) I := ⟨by simpa using hx, by simpa using hgi, by simpa using hgi2⟩
        have hiS : i ∈ S := by
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hik, ?_⟩
          rcases hdich i hik with h | h
          · exact h
          · exact absurd hyZ (h _ hcell)
        simp only [mem_iUnion]
        exact ⟨i, hiS, hgi, hgi2⟩
    refine ⟨∑ i ∈ S, (α (i + 1) - α i), ∑ i ∈ S, (β (i + 1) - β i), fun x hx => ?_⟩
    have hvol : volume (secSet Z x) = volume (⋃ i ∈ S, Ioo (g i x) (g (i + 1) x)) := by
      apply le_antisymm
      · calc volume (secSet Z x) ≤ volume ((⋃ i ∈ S, Ioo (g i x) (g (i + 1) x)) ∪
              (((Finset.range (k + 1)).image (fun m => g m x) : Finset ℝ) : Set ℝ)) := measure_mono (hsub x hx)
          _ ≤ volume (⋃ i ∈ S, Ioo (g i x) (g (i + 1) x)) +
              volume (((Finset.range (k + 1)).image (fun m => g m x) : Finset ℝ) : Set ℝ) := measure_union_le _ _
          _ = volume (⋃ i ∈ S, Ioo (g i x) (g (i + 1) x)) := by
              rw [(Finset.finite_toSet _).measure_zero, add_zero]
      · exact measure_mono (hsup x hx)
    have hpd : (↑S : Set ℕ).PairwiseDisjoint (fun i => Ioo (g i x) (g (i + 1) x)) := by
      intro i hi j hj hij
      have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      rcases lt_or_gt_of_ne hij with h | h
      · exact disjoint_gaps (fun m => g m x) (hmono x hx (i + 1) j h (by omega))
      · exact (disjoint_gaps (fun m => g m x) (hmono x hx (j + 1) i h (by omega))).symm
    have hsum : volume (⋃ i ∈ S, Ioo (g i x) (g (i + 1) x)) =
        ∑ i ∈ S, ENNReal.ofReal (g (i + 1) x - g i x) := by
      rw [measure_biUnion_finset hpd (fun i _ => measurableSet_Ioo)]
      simp [Real.volume_Ioo]
    have hpos : ∀ i ∈ S, 0 ≤ g (i + 1) x - g i x := by
      intro i hi
      have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      linarith [hmono x hx i (i + 1) (by omega) (by omega)]
    unfold Lsec
    rw [hvol, hsum, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
    rw [Finset.sum_congr rfl (fun i hi => ENNReal.toReal_ofReal (hpos i hi))]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hg]; ring

end Erdos634.Laczkovich.L1990NC2

#print axioms Erdos634.Laczkovich.L1990NC2.lsec_affine_of_graphs
