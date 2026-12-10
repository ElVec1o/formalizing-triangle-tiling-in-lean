import Mathlib
import Erdos634.Draft.L1990LocC
import Erdos634.Draft.L1990LocD

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3 for non-convex P -- leaf LocE: assembly of the local concavity of the section length

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

Step 6 of `internal working notes`.
`geomLoc_abstract`: let `Z` be compact, `x1` real, and suppose (a) the frontier meets the line `x = x1` in finitely many points, (b) `Z` is locally convex at each of them,
(c) near each of them the sections persist (nonempty in the window for all small `|h|`).  Then `Lsec Z` is concave on some interval `(x1 - D, x1 + D)`:
it is a constant plus a finite sum of window functions (`window_concave`).
-/

namespace Erdos634.Laczkovich.L1990Loc

open MeasureTheory Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990F3 Erdos634.Laczkovich.L1990F4a
open Erdos634.Laczkovich.L1990F4b

theorem mean_mem {a b u w p q : ℝ} (hu1 : a < u) (hu2 : u < b) (hw1 : a < w) (hw2 : w < b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p + q) : a < (p * u + q * w) / (p + q) ∧ (p * u + q * w) / (p + q) < b := by
  constructor
  · rw [lt_div_iff₀ hpq]
    rcases hp.eq_or_lt with h0 | h0
    · subst h0; nlinarith
    · nlinarith [mul_nonneg hq (sub_nonneg.2 hw1.le)]
  · rw [div_lt_iff₀ hpq]
    rcases hp.eq_or_lt with h0 | h0
    · subst h0; nlinarith
    · nlinarith [mul_nonneg hq (sub_nonneg.2 hw2.le)]

theorem geomLoc_abstract {Z : Set Plane} (hZ : IsCompact Z) (x1 : ℝ)
    (hfin : {y : ℝ | mkPt x1 y ∈ frontier Z}.Finite)
    (hloc : ∀ y : ℝ, mkPt x1 y ∈ frontier Z → ∃ ε : ℝ, 0 < ε ∧ Convex ℝ (Z ∩ Metric.ball (mkPt x1 y) ε))
    (hpers : ∀ y : ℝ, mkPt x1 y ∈ frontier Z → ∀ η : ℝ, 0 < η →
      ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, |h| < d → ∃ y', |y' - y| < η ∧ mkPt (x1 + h) y' ∈ Z) :
    ∃ D : ℝ, 0 < D ∧ ConcaveOnIoo (Lsec Z) (x1 - D) (x1 + D) := by
  classical
  set T : Set ℝ := {y : ℝ | mkPt x1 y ∈ frontier Z} with hT
  choose! eps heps hconvε using hloc
  -- bound on ordinates
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ q ∈ Z, |q 1| ≤ B := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hZ.image (show Continuous (fun q : Plane => q 1) by fun_prop)).isBounded
    exact ⟨C, fun q hq => by simpa using hC _ ⟨q, hq, rfl⟩⟩
  -- separation radius and the window half-height eta
  have hsep : ∀ a : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ T, t ≠ a → ρ ≤ |a - t| := fun a => sep_finite hfin a
  choose ρ hρ0 hρ using hsep
  obtain ⟨m, hm0, hm⟩ := fin_min hfin (fun a => min (ρ a) (eps a)) (fun a ha => lt_min (hρ0 a) (heps a ha))
  set η : ℝ := m / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hηeps : ∀ a ∈ T, η * 4 ≤ eps a := fun a ha => by
    have := (hm a ha).trans (min_le_right _ _); rw [hη]; linarith
  have hηsep : ∀ a ∈ T, ∀ t ∈ T, t ≠ a → 2 * η < |a - t| := fun a ha t ht hta => by
    have h1 := (hm a ha).trans (min_le_left _ _)
    have h2 := hρ a t ht hta
    rw [hη]; linarith
  -- persistence radii
  choose! dd hdd0 hdd using fun y (hy : y ∈ T) => hpers y hy η hη0
  obtain ⟨m2, hm20, hm2⟩ := fin_min hfin dd (fun a ha => hdd0 a ha)
  -- the part of the line away from the windows
  set K : Set ℝ := Set.Icc (-B - 1) (B + 1) \ ⋃ y ∈ T, Set.Ioo (y - η) (y + η) with hK
  have hKc : IsCompact K := isCompact_Icc.diff (isOpen_biUnion fun y _ => isOpen_Ioo)
  have hKfr : ∀ y ∈ K, mkPt x1 y ∉ frontier Z := by
    intro y hy hfr
    exact hy.2 (Set.mem_biUnion hfr ⟨by linarith, by linarith⟩)
  obtain ⟨δ, hδ0, hδ⟩ := stable_part hZ.isClosed hKc x1 hKfr
  set D : ℝ := min (min m2 (m / 4)) δ with hD
  have hD0 : 0 < D := lt_min (lt_min hm20 (by linarith)) hδ0
  have hDm2 : D ≤ m2 := (min_le_left _ _).trans (min_le_left _ _)
  have hDm : D ≤ m / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hDδ : D ≤ δ := min_le_right _ _
  -- window functions
  have hwin : ∀ y ∈ T, ConcaveOnIoo (Lsec (boxPiece Z x1 y D η)) (x1 - D) (x1 + D) ∧
      ∀ h : ℝ, |h| < D → Lsec (boxPiece Z x1 y D η) (x1 + h) =
        (volume (secSet Z (x1 + h) ∩ Set.Ioo (y - η) (y + η))).toReal := by
    intro y hy
    refine window_concave hZ (hconvε y hy) (by have := hηeps y hy; rw [hη] at this ⊢; linarith [hD0]) ?_
    intro h hh
    exact hdd y hy h (lt_of_lt_of_le hh (hDm2.trans (hm2 y hy)))
  -- constant part
  set c : ℝ := (volume (K ∩ {y | mkPt x1 y ∈ Z})).toReal with hc
  have hsum : ∀ h : ℝ, |h| < D → Lsec Z (x1 + h) = c + ∑ y ∈ hfin.toFinset, Lsec (boxPiece Z x1 y D η) (x1 + h) := by
    intro h hh
    set S : Set ℝ := secSet Z (x1 + h) with hS
    have hSc : IsCompact S := isCompact_secSet Z hZ (x1 + h)
    have hSm : MeasurableSet S := hSc.isClosed.measurableSet
    have hSK : S ∩ K = K ∩ {y | mkPt x1 y ∈ Z} := by
      ext y
      constructor
      · rintro ⟨hy1, hy2⟩
        exact ⟨hy2, ((hδ h (lt_of_lt_of_le hh hDδ) y hy2).1 hy1)⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨((hδ h (lt_of_lt_of_le hh hDδ) y hy1).2 hy2), hy1⟩
    have hcover : S = (S ∩ K) ∪ ⋃ y ∈ hfin.toFinset, (S ∩ Set.Ioo (y - η) (y + η)) := by
      ext s
      constructor
      · intro hs
        have hsb : |s| ≤ B := by simpa using hB _ hs
        by_cases hk : s ∈ K
        · exact Or.inl ⟨hs, hk⟩
        · right
          have : s ∈ ⋃ y ∈ T, Set.Ioo (y - η) (y + η) := by
            by_contra hn
            exact hk ⟨⟨by linarith [(abs_le.1 hsb).1], by linarith [(abs_le.1 hsb).2]⟩, hn⟩
          obtain ⟨y, hy, hsy⟩ := Set.mem_iUnion₂.1 this
          exact Set.mem_iUnion₂.2 ⟨y, hfin.mem_toFinset.2 hy, hs, hsy⟩
      · rintro (h1 | h1)
        · exact h1.1
        · obtain ⟨y, _, hy⟩ := Set.mem_iUnion₂.1 h1
          exact hy.1
    have hdisjK : Disjoint (S ∩ K) (⋃ y ∈ hfin.toFinset, (S ∩ Set.Ioo (y - η) (y + η))) := by
      rw [Set.disjoint_left]
      rintro s ⟨_, hk⟩ hs
      obtain ⟨y, hy, hsy⟩ := Set.mem_iUnion₂.1 hs
      exact hk.2 (Set.mem_biUnion (hfin.mem_toFinset.1 hy) hsy.2)
    have hpair : (↑hfin.toFinset : Set ℝ).PairwiseDisjoint (fun y => S ∩ Set.Ioo (y - η) (y + η)) := by
      intro a ha t ht hat
      rw [Function.onFun, Set.disjoint_left]
      rintro s ⟨_, hs1⟩ ⟨_, hs2⟩
      have := hηsep a (hfin.mem_toFinset.1 ha) t (hfin.mem_toFinset.1 ht) (Ne.symm hat)
      rw [abs_lt] at *
      have h1 := Set.mem_Ioo.1 hs1
      have h2 := Set.mem_Ioo.1 hs2
      rcases le_total a t with hle | hle
      · rw [abs_of_nonpos (by linarith)] at this; linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [abs_of_nonneg (by linarith)] at this; linarith [h1.1, h1.2, h2.1, h2.2]
    have hmeas : ∀ y ∈ hfin.toFinset, MeasurableSet (S ∩ Set.Ioo (y - η) (y + η)) :=
      fun y _ => hSm.inter measurableSet_Ioo
    have hvol : volume S = volume (S ∩ K) + ∑ y ∈ hfin.toFinset, volume (S ∩ Set.Ioo (y - η) (y + η)) := by
      conv_lhs => rw [hcover]
      rw [measure_union hdisjK (Finset.measurableSet_biUnion _ hmeas), measure_biUnion_finset hpair hmeas]
    have hfinS : ∀ y, volume (S ∩ Set.Ioo (y - η) (y + η)) ≠ ⊤ := fun y =>
      ne_top_of_le_ne_top hSc.measure_lt_top.ne (measure_mono Set.inter_subset_left)
    have hfinK : volume (S ∩ K) ≠ ⊤ := ne_top_of_le_ne_top hSc.measure_lt_top.ne (measure_mono Set.inter_subset_left)
    unfold Lsec
    rw [← hS, hvol, ENNReal.toReal_add hfinK (ENNReal.sum_ne_top.2 fun y _ => hfinS y), ENNReal.toReal_sum (fun y _ => hfinS y), hSK]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    exact ((hwin y (hfin.mem_toFinset.1 hy)).2 h hh).symm
  -- concavity
  refine ⟨D, hD0, ?_⟩
  intro u w p q h1 h2 h3 h4 hp hq hpq
  obtain ⟨hm1, hm2'⟩ := mean_mem h1 h2 h3 h4 hp hq hpq
  have eu := hsum (u - x1) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have ew := hsum (w - x1) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have em := hsum ((p * u + q * w) / (p + q) - x1) (abs_lt.2 ⟨by linarith, by linarith⟩)
  simp only [add_sub_cancel] at eu ew em
  rw [eu, ew, em]
  have hs : ∑ y ∈ hfin.toFinset, (p * Lsec (boxPiece Z x1 y D η) u + q * Lsec (boxPiece Z x1 y D η) w) ≤
      ∑ y ∈ hfin.toFinset, (p + q) * Lsec (boxPiece Z x1 y D η) ((p * u + q * w) / (p + q)) :=
    Finset.sum_le_sum fun y hy => (hwin y (hfin.mem_toFinset.1 hy)).1 u w p q h1 h2 h3 h4 hp hq hpq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  nlinarith [hs]

end Erdos634.Laczkovich.L1990Loc

#print axioms Erdos634.Laczkovich.L1990Loc.geomLoc_abstract
