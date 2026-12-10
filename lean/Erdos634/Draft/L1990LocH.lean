import Mathlib
import Erdos634.Draft.L1990NCB

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3 for non-convex P -- leaf LocH: Lemma 3 from LOCAL concavity of the section length

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3 and Theorem 1), Beeson-Zhang.

`GeomLoc R x1`: the section length of the region is concave on some interval `(x1 - D, x1 + D)`.  This is all `slope_lemma` needs; it replaces `GeomNC`
(concavity on the whole tile-vertex gap, false at abscissas of vertices of non-convex polygons).  The body of `L1990NC.lemma3_sorted_nc` (L1990NCB, not edited)
is copied; the only change is how `hconc` is produced (restriction of the concavity interval to `(max a (x1-D), min b (x1+D))`).
-/

namespace Erdos634.Laczkovich.L1990Loc

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990F1 Erdos634.Laczkovich.L1990F2 Erdos634.Laczkovich.L1990F3
open Erdos634.Laczkovich.L1990F4a Erdos634.Laczkovich.L1990F4b Erdos634.Laczkovich.L1990F5
open Erdos634.Laczkovich.L1990F6a Erdos634.Laczkovich.L1990F6b Erdos634.Laczkovich.L1990F6c
open Erdos634.Laczkovich.L1990A (Balance)

/-- local concavity of the section length of the region around `x1`. -/
def GeomLoc {N : ℕ} (R : RegionDissection N) (x1 : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ConcaveOnIoo (Lsec R.region) (x1 - D) (x1 + D)

/-- the old global hypothesis implies the local one. -/
theorem geomLoc_of_geomNC {N : ℕ} (R : RegionDissection N) {x1 : ℝ} (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z)
    (h : Erdos634.Laczkovich.L1990NC.GeomNC R x1) : GeomLoc R x1 := by
  obtain ⟨a, b, haX, hbX, hax, hxb, hgap⟩ := exists_gap R hlo hhi
  refine ⟨min (x1 - a) (b - x1), lt_min (by linarith) (by linarith), ?_⟩
  intro u w p q h1 h2 h3 h4 hp hq hpq
  have e1 : x1 - min (x1 - a) (b - x1) ≥ a := by
    have := min_le_left (x1 - a) (b - x1); linarith
  have e2 : x1 + min (x1 - a) (b - x1) ≤ b := by
    have := min_le_right (x1 - a) (b - x1); linarith
  exact h a b haX hbX hax hxb hgap u w p q (by linarith) (by linarith) (by linarith) (by linarith) hp hq hpq

/-- **Lemma 3 (Laczkovich 1990), sorted tiles, local geometry.** -/
theorem lemma3_sorted_loc {N : ℕ} (R : RegionDissection N)
    (hs : ∀ i, px (R.tile i) 0 ≤ px (R.tile i) 1 ∧ px (R.tile i) 1 ≤ px (R.tile i) 2)
    (F : Subfield ℝ) (hF : ∀ i, SlopeIn F (R.tile i))
    {x1 : ℝ} (hgeom : GeomLoc R x1) (hx1 : x1 ∈ absc R) (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z) :
    Balance F (absc R) x1 := by
  classical
  obtain ⟨a, b, haX, hbX, hax, hxb, hgap⟩ := exists_gap R hlo hhi
  have hdL : ∀ i k, px (R.tile i) k ≤ a ∨ x1 ≤ px (R.tile i) k := by
    intro i k
    rcases hgap _ (mem_absc R i k) with h | h | h
    · exact Or.inl h
    · exact Or.inr h.ge
    · exact Or.inr (by linarith)
  have hdR : ∀ i k, px (R.tile i) k ≤ x1 ∨ b ≤ px (R.tile i) k := by
    intro i k
    rcases hgap _ (mem_absc R i k) with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inl h.le
    · exact Or.inr h
  -- the section length on both sides of `x1`
  have gL : ∀ x, a < x → x < x1 → Lsec R.region x =
      (∑ i, (leftData (R.tile i) x1).1) + (∑ i, (leftData (R.tile i) x1).2) * (x - x1) := by
    intro x h1 h2
    have hxX : x ∉ absc R := fun hx => by
      rcases hgap x hx with h | h | h <;> linarith
    rw [sum_sections R hs hxX, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tileLen_left (R.tile i) (hs i).1 (hs i).2 (hdL i) h1 h2
  have gR : ∀ x, x1 < x → x < b → Lsec R.region x =
      (∑ i, (rightData (R.tile i) x1).1) + (∑ i, (rightData (R.tile i) x1).2) * (x - x1) := by
    intro x h1 h2
    have hxX : x ∉ absc R := fun hx => by
      rcases hgap x hx with h | h | h <;> linarith
    rw [sum_sections R hs hxX, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => tileLen_right (R.tile i) (hs i).1 (hs i).2 (hdR i) h1 h2
  -- local concavity, restricted to the interval (a', b')
  obtain ⟨D, hD0, hconc0⟩ := hgeom
  have hax' : max a (x1 - D) < x1 := max_lt hax (by linarith)
  have hxb' : x1 < min b (x1 + D) := lt_min hxb (by linarith)
  have hconc : ConcaveOnIoo (Lsec R.region) (max a (x1 - D)) (min b (x1 + D)) := by
    intro u w p q h1 h2 h3 h4 hp hq hpq
    exact hconc0 u w p q (lt_of_le_of_lt (le_max_right _ _) h1) (lt_of_lt_of_le h2 (min_le_right _ _))
      (lt_of_le_of_lt (le_max_right _ _) h3) (lt_of_lt_of_le h4 (min_le_right _ _)) hp hq hpq
  obtain ⟨hAB, hβα⟩ := slope_lemma hax' hxb'
    (fun x h1 h2 => gL x (lt_of_le_of_lt (le_max_left _ _) h1) h2)
    (fun x h1 h2 => gR x h1 (lt_of_lt_of_le h2 (min_le_left _ _))) hconc
  have hU : ∑ i, dU (R.tile i) x1 = 0 := by
    unfold dU; rw [Finset.sum_sub_distrib]; linarith
  have hS : 0 ≤ ∑ i, dS (R.tile i) x1 := by
    unfold dS; rw [Finset.sum_sub_distrib]; linarith
  -- case analysis on the tiles
  by_cases hK : ∃ i, px (R.tile i) 0 < x1 ∧ px (R.tile i) 1 = x1 ∧ x1 < px (R.tile i) 2
  · -- a kink tile
    obtain ⟨i, a0, a1, a2⟩ := hK
    obtain ⟨t, s, ht, hs', ht0, hs0, hts⟩ :=
      kink_data F (R.tile i) (hF i) (by rw [a1]; exact a0) (by rw [a1]; exact a2)
    rw [a1] at hts
    refine balance_of_sums F (absc R) x1 ({i} : Finset (Fin N)) ({i} : Finset (Fin N))
      (Finset.singleton_nonempty i) (Finset.singleton_nonempty i) (fun _ => px (R.tile i) 0) (fun _ => t)
      (fun _ => px (R.tile i) 2) (fun _ => s) ?_ ?_ ?_
    · intro j hj; exact ⟨mem_absc R i 0, a0, ht, ht0⟩
    · intro j hj; exact ⟨mem_absc R i 2, a2, hs', hs0⟩
    · simp only [Finset.sum_singleton]; exact hts
  · push_neg at hK
    -- vertical tiles
    obtain ⟨Ev, hEv⟩ : ∃ Ev : Finset (Fin N), Ev = Finset.univ.filter
      (fun i => px (R.tile i) 0 < x1 ∧ px (R.tile i) 1 = x1 ∧ px (R.tile i) 2 = x1) := ⟨_, rfl⟩
    obtain ⟨Sv, hSv⟩ : ∃ Sv : Finset (Fin N), Sv = Finset.univ.filter
      (fun i => px (R.tile i) 0 = x1 ∧ px (R.tile i) 1 = x1 ∧ x1 < px (R.tile i) 2) := ⟨_, rfl⟩
    have memEv : ∀ i, i ∈ Ev ↔ (px (R.tile i) 0 < x1 ∧ px (R.tile i) 1 = x1 ∧ px (R.tile i) 2 = x1) := by
      intro i; rw [hEv]; simp
    have memSv : ∀ i, i ∈ Sv ↔ (px (R.tile i) 0 = x1 ∧ px (R.tile i) 1 = x1 ∧ x1 < px (R.tile i) 2) := by
      intro i; rw [hSv]; simp
    have hdu : ∀ i, dU (R.tile i) x1 = (if i ∈ Ev then hT (R.tile i) else 0) -
        (if i ∈ Sv then hT (R.tile i) else 0) := by
      intro i
      rcases tile_cases (R.tile i) (hs i).1 (hs i).2 x1 with ⟨a0, a1, a2, _⟩ | ⟨a0, a1, a2, hu, _⟩ |
        ⟨a0, a1, a2, hu, _⟩ | ⟨a1, hu, _⟩
      · exact absurd a2 (not_lt.2 (hK i a0 a1))
      · have hi : i ∈ Ev := (memEv i).2 ⟨a0, a1, a2⟩
        have hi' : i ∉ Sv := fun h => absurd ((memSv i).1 h).1 (ne_of_lt a0)
        rw [if_pos hi, if_neg hi', hu]; ring
      · have hi : i ∈ Sv := (memSv i).2 ⟨a0, a1, a2⟩
        have hi' : i ∉ Ev := fun h => absurd a0 (ne_of_lt ((memEv i).1 h).1)
        rw [if_pos hi, if_neg hi', hu]; ring
      · have hi : i ∉ Ev := fun h => absurd ((memEv i).1 h).2.1 a1
        have hi' : i ∉ Sv := fun h => absurd ((memSv i).1 h).2.1 a1
        rw [if_neg hi, if_neg hi', hu]; ring
    have hsum_h : ∑ i ∈ Ev, hT (R.tile i) = ∑ i ∈ Sv, hT (R.tile i) := by
      have h0 : ∑ i, dU (R.tile i) x1 = ∑ i, ((if i ∈ Ev then hT (R.tile i) else 0) -
          (if i ∈ Sv then hT (R.tile i) else 0)) := Finset.sum_congr rfl fun i _ => hdu i
      rw [hU, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.univ_inter] at h0
      linarith
    have hpos : ∀ i, 0 < hT (R.tile i) := fun i => hT_pos _ (hs i).1 (hs i).2
    by_cases hV : Ev.Nonempty ∨ Sv.Nonempty
    · have hEne : Ev.Nonempty := by
        rcases hV with h | h
        · exact h
        · by_contra hE
          rw [Finset.not_nonempty_iff_eq_empty] at hE
          rw [hE, Finset.sum_empty] at hsum_h
          have : 0 < ∑ i ∈ Sv, hT (R.tile i) := Finset.sum_pos (fun i _ => hpos i) h
          linarith
      have hSne : Sv.Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        rw [hE, Finset.sum_empty] at hsum_h
        have : 0 < ∑ i ∈ Ev, hT (R.tile i) := Finset.sum_pos (fun i _ => hpos i) hEne
        linarith
      have hevd : ∀ i, i ∈ Ev → ∃ t : ℝ, t ∈ F ∧ 0 < t ∧ hT (R.tile i) = t * (x1 - px (R.tile i) 0) := by
        intro i hi
        have hi' := (memEv i).1 hi
        exact ev_data F (R.tile i) (hF i) hi'.1 hi'.2.1 hi'.2.2
      have hsvd : ∀ i, i ∈ Sv → ∃ s : ℝ, s ∈ F ∧ 0 < s ∧ hT (R.tile i) = s * (px (R.tile i) 2 - x1) := by
        intro i hi
        have hi' := (memSv i).1 hi
        exact sv_data F (R.tile i) (hF i) hi'.1 hi'.2.1 hi'.2.2
      choose! t ht using hevd
      choose! s hs' using hsvd
      refine balance_of_sums F (absc R) x1 Ev Sv hEne hSne (fun i => px (R.tile i) 0) t
        (fun i => px (R.tile i) 2) s ?_ ?_ ?_
      · intro i hi
        exact ⟨mem_absc R i 0, ((memEv i).1 hi).1, (ht i hi).1, (ht i hi).2.1⟩
      · intro j hj
        exact ⟨mem_absc R j 2, ((memSv j).1 hj).2.2, (hs' j hj).1, (hs' j hj).2.1⟩
      · calc ∑ i ∈ Ev, t i * (x1 - px (R.tile i) 0) = ∑ i ∈ Ev, hT (R.tile i) :=
            Finset.sum_congr rfl fun i hi => ((ht i hi).2.2).symm
          _ = ∑ j ∈ Sv, hT (R.tile j) := hsum_h
          _ = ∑ j ∈ Sv, s j * (px (R.tile j) 2 - x1) :=
            Finset.sum_congr rfl fun j hj => (hs' j hj).2.2
    · exfalso
      obtain ⟨hEe, hSe⟩ := not_or.1 hV
      have hle : ∀ i, dS (R.tile i) x1 ≤ 0 := by
        intro i
        rcases tile_cases (R.tile i) (hs i).1 (hs i).2 x1 with ⟨a0, a1, a2, _⟩ | ⟨a0, a1, a2, _⟩ |
          ⟨a0, a1, a2, _⟩ | ⟨a1, _, hle, _⟩
        · exact absurd a2 (not_lt.2 (hK i a0 a1))
        · exact absurd ⟨i, (memEv i).2 ⟨a0, a1, a2⟩⟩ hEe
        · exact absurd ⟨i, (memSv i).2 ⟨a0, a1, a2⟩⟩ hSe
        · exact hle
      obtain ⟨i0, k0, hk0⟩ := (mem_absc_iff R x1).1 hx1
      have hlt : dS (R.tile i0) x1 < 0 := by
        rcases tile_cases (R.tile i0) (hs i0).1 (hs i0).2 x1 with ⟨a0, a1, a2, _⟩ | ⟨a0, a1, a2, _⟩ |
          ⟨a0, a1, a2, _⟩ | ⟨a1, _, _, hlt⟩
        · exact absurd a2 (not_lt.2 (hK i0 a0 a1))
        · exact absurd ⟨i0, (memEv i0).2 ⟨a0, a1, a2⟩⟩ hEe
        · exact absurd ⟨i0, (memSv i0).2 ⟨a0, a1, a2⟩⟩ hSe
        · exact hlt ⟨k0, hk0⟩
      have hsl : ∑ i, dS (R.tile i) x1 < ∑ _i : Fin N, (0 : ℝ) :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨i0, Finset.mem_univ _, hlt⟩
      simp only [Finset.sum_const_zero] at hsl
      linarith

/-- **Lemma 3, region dissection, local geometry as hypothesis.** -/
theorem lemma3_geometry_loc {N : ℕ} (R : RegionDissection N) (F : Subfield ℝ)
    (hF : ∀ i, SlopeIn F (R.tile i)) {x1 : ℝ} (hgeom : GeomLoc R x1) (hx1 : x1 ∈ absc R)
    (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z) : Balance F (absc R) x1 := by
  have hg : GeomLoc (sortedDissection R) x1 := hgeom
  have h := lemma3_sorted_loc (sortedDissection R) (sorted_tile_sorted R) F (slopeIn_sorted R F hF) hg
    (by rw [absc_sorted]; exact hx1) (by rw [absc_sorted]; exact hlo) (by rw [absc_sorted]; exact hhi)
  rw [absc_sorted] at h
  exact h

end Erdos634.Laczkovich.L1990Loc

#print axioms Erdos634.Laczkovich.L1990Loc.lemma3_geometry_loc
#print axioms Erdos634.Laczkovich.L1990Loc.geomLoc_of_geomNC
