import Erdos634.Draft.LaczFormal1990F4a
import Erdos634.Draft.LaczFormal1990F4b
import Erdos634.Draft.LaczFormal1990F5
import Erdos634.Draft.LaczFormal1990F6a

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F6b: Lemma 3 for a region dissection with sorted tiles

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3, Theorems 1 and 2; DCG 48 (2012), Lemma 3.9).

`lemma3_sorted`: let `R` be a dissection of a convex region into triangles whose vertices `pts 0, pts 1, pts 2` are sorted by
abscissa, all of whose non-vertical sides have slope in the subfield `F`; let `X = absc R` be the set of vertex abscissas.  For every
`x1 ∈ X` with an element of `X` below and one above, `Balance F X x1` holds.

Route (not the printed case analysis of vertices and sectors): the vertical section length `L(x)` of the region is concave
(`F4b`), equal to the sum of the tent functions of the tiles off `X` (`F3`), hence affine on both sides of `x1`; concavity gives no
jump and a slope that can only drop (`F4a`).  Tile by tile (`F5`): a kink tile `p0 < p1 = x1 < p2` gives `lemma3_case_i`; vertical
sides give the jump balance (case (ii)); extreme vertices alone would make the slope rise, contradicting concavity.
-/

namespace Erdos634.Laczkovich.L1990F6b

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990F1 Erdos634.Laczkovich.L1990F2 Erdos634.Laczkovich.L1990F3
open Erdos634.Laczkovich.L1990F4a Erdos634.Laczkovich.L1990F4b Erdos634.Laczkovich.L1990F5
open Erdos634.Laczkovich.L1990F6a
open Erdos634.Laczkovich.L1990A (Balance)

theorem exists_gap {N : ℕ} (R : RegionDissection N) {x1 : ℝ} (hlo : ∃ y ∈ absc R, y < x1)
    (hhi : ∃ z ∈ absc R, x1 < z) :
    ∃ a b : ℝ, a ∈ absc R ∧ b ∈ absc R ∧ a < x1 ∧ x1 < b ∧ ∀ y ∈ absc R, y ≤ a ∨ y = x1 ∨ b ≤ y := by
  classical
  obtain ⟨y0, hy0, hy0l⟩ := hlo
  obtain ⟨z0, hz0, hz0l⟩ := hhi
  have hne1 : ((absc R).filter (· < x1)).Nonempty := ⟨y0, Finset.mem_filter.2 ⟨hy0, hy0l⟩⟩
  have hne2 : ((absc R).filter (x1 < ·)).Nonempty := ⟨z0, Finset.mem_filter.2 ⟨hz0, hz0l⟩⟩
  have ha := Finset.max'_mem _ hne1
  have hb := Finset.min'_mem _ hne2
  rw [Finset.mem_filter] at ha hb
  refine ⟨_, _, ha.1, hb.1, ha.2, hb.2, ?_⟩
  intro y hy
  rcases lt_trichotomy y x1 with h | h | h
  · left; exact Finset.le_max' _ y (Finset.mem_filter.2 ⟨hy, h⟩)
  · right; left; exact h
  · right; right; exact Finset.min'_le _ y (Finset.mem_filter.2 ⟨hy, h⟩)

theorem isCompact_region {N : ℕ} (R : RegionDissection N) : IsCompact R.region := by
  rw [← R.covers]
  exact isCompact_iUnion fun i => (R.tile i).isCompact

theorem vertex_mem_region {N : ℕ} (R : RegionDissection N) (i : Fin N) (k : Fin 3) :
    (R.tile i).pts k ∈ R.region := by
  rw [← R.covers]
  exact Set.mem_iUnion.2 ⟨i, subset_convexHull ℝ _ (Set.mem_range_self k)⟩

theorem exists_point_at {N : ℕ} (R : RegionDissection N) {a : ℝ} (ha : a ∈ absc R) :
    ∃ z ∈ R.region, z 0 = a := by
  obtain ⟨i, k, h⟩ := (mem_absc_iff R a).1 ha
  exact ⟨(R.tile i).pts k, vertex_mem_region R i k, h⟩

theorem p1_cases (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) {x1 : ℝ} (h : px T 1 = x1) :
    (px T 0 < x1 ∧ x1 < px T 2) ∨ (px T 0 < x1 ∧ px T 2 = x1) ∨ (px T 0 = x1 ∧ x1 < px T 2) := by
  have hp := p0_lt_p2 T h01 h12
  rcases lt_or_eq_of_le (h ▸ h01 : px T 0 ≤ x1) with a | a
  · rcases lt_or_eq_of_le (h ▸ h12 : x1 ≤ px T 2) with b | b
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr (Or.inl ⟨a, b.symm⟩)
  · rcases lt_or_eq_of_le (h ▸ h12 : x1 ≤ px T 2) with b | b
    · exact Or.inr (Or.inr ⟨a, b⟩)
    · exfalso; linarith

/-- one of the five behaviours of a tile at `x1`. -/
theorem tile_cases (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) (x1 : ℝ) :
    (px T 0 < x1 ∧ px T 1 = x1 ∧ x1 < px T 2 ∧ dU T x1 = 0 ∧ 0 < dS T x1) ∨
    (px T 0 < x1 ∧ px T 1 = x1 ∧ px T 2 = x1 ∧ dU T x1 = hT T ∧ 0 < dS T x1) ∨
    (px T 0 = x1 ∧ px T 1 = x1 ∧ x1 < px T 2 ∧ dU T x1 = - hT T ∧ 0 < dS T x1) ∨
    (px T 1 ≠ x1 ∧ dU T x1 = 0 ∧ dS T x1 ≤ 0 ∧ ((∃ k, px T k = x1) → dS T x1 < 0)) := by
  by_cases h1 : px T 1 = x1
  · rcases p1_cases T h01 h12 h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, h1, b, classify_kink T h01 h12 x1 a h1 b⟩
    · exact Or.inr (Or.inl ⟨a, h1, b, classify_ev T h01 h12 x1 a h1 b⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, h1, b, classify_sv T h01 h12 x1 a h1 b⟩))
  · by_cases hex : ∃ k, px T k = x1
    · obtain ⟨hu, hs⟩ := classify_neg T h01 h12 x1 h1 hex
      exact Or.inr (Or.inr (Or.inr ⟨h1, hu, hs.le, fun _ => hs⟩))
    · have hz : ∀ k, px T k ≠ x1 := fun k hk => hex ⟨k, hk⟩
      obtain ⟨hu, hs⟩ := classify_zero T h01 h12 x1 hz
      exact Or.inr (Or.inr (Or.inr ⟨h1, hu, hs.le, fun h => absurd h hex⟩))

/-- **Lemma 3 (Laczkovich 1990), sorted tiles.** -/
theorem lemma3_sorted {N : ℕ} (R : RegionDissection N)
    (hs : ∀ i, px (R.tile i) 0 ≤ px (R.tile i) 1 ∧ px (R.tile i) 1 ≤ px (R.tile i) 2)
    (hconv : Convex ℝ R.region) (F : Subfield ℝ) (hF : ∀ i, SlopeIn F (R.tile i))
    {x1 : ℝ} (hx1 : x1 ∈ absc R) (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z) :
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
  -- concavity
  obtain ⟨zlo, hzlo, hzlo0⟩ := exists_point_at R haX
  obtain ⟨zhi, hzhi, hzhi0⟩ := exists_point_at R hbX
  have hne : ∀ u, a < u → u < b → (secSet R.region u).Nonempty := fun u h1 h2 =>
    secSet_nonempty_of_between R.region hconv hzlo hzhi (by rw [hzlo0]; exact h1.le) (by rw [hzhi0]; exact h2.le)
  have hconc : ConcaveOnIoo (Lsec R.region) a b := by
    intro u w p q h1 h2 h3 h4 hp hq hpq
    exact lsec_concave R.region (isCompact_region R) hconv (hne u h1 h2) (hne w h3 h4) hp hq hpq
  obtain ⟨hAB, hβα⟩ := slope_lemma hax hxb gL gR hconc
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

end Erdos634.Laczkovich.L1990F6b
