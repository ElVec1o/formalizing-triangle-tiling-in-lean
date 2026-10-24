import Mathlib
import Erdos634.Draft.LaczFormal23O
import Erdos634.Draft.LaczFormal23U
import Erdos634.Draft.LaczFormal1990Z
import Erdos634.Draft.LaczFormal1990Z2

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part V: Theorem 23 for congruent tiles

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 23, p.300; DCG 48 (2012), Theorem 3.6 'only if'),
Beeson-Zhang.

`thm23_unit`: a dissection of `[0,1] x [0,H]` into congruent copies of a triangle `M`: either `M` has a right angle, or its angles are,
in some order, `(pi/12, pi/4, 2pi/3)`, `(pi/8, pi/4, 5pi/8)`, `(pi/6, pi/6, 2pi/3)` or `(pi/4, pi/3, 5pi/12)`.
`thm23_congruent`: the same for an arbitrary rectangle `pgramSet O u w`, `u perp w`.

This is Theorem 23 of Laczkovich (1990) for the case of CONGRUENT tiles (all that DCG 48 Theorem 3.6 uses); the case of merely similar
tiles (varying scales) is not covered BY THIS FILE (header refreshed 2026-10-24, comment-only): the conjugate-tiling step here uses the common
area of the tiles.  Later files in the 23-chain (see the audit laczkovich_A2, and the ZA module) address the remaining statement; this file proves exactly `thm23_unit` and `thm23_congruent`.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.RegionDissection

namespace Erdos634.Laczkovich.L23V

open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L1990S (tauOf tauOf_spec)
open Erdos634.Laczkovich.L23F (vtx cnt origin_vertex total_cnt)
open Erdos634.Laczkovich.L23U (thm23_arith T4q)
open Erdos634.Laczkovich.L23O (conj_data)
open Erdos634.Laczkovich.L23L (angleAt_sum)

/-- the four triples of Theorem 23 (angles in radians, in the order of `T4q`) -/
def T4pi (a b c : ℝ) : Prop :=
  (a = Real.pi / 12 ∧ b = Real.pi / 4 ∧ c = 2 * Real.pi / 3) ∨
  (a = Real.pi / 8 ∧ b = Real.pi / 4 ∧ c = 5 * Real.pi / 8) ∨
  (a = Real.pi / 6 ∧ b = Real.pi / 6 ∧ c = 2 * Real.pi / 3) ∨
  (a = Real.pi / 4 ∧ b = Real.pi / 3 ∧ c = 5 * Real.pi / 12)

theorem sumA_of {n : ℕ} (hn : 0 < n) (A : Fin 3 → ℕ) (a : Fin 3 → ℝ) (haA : ∀ l, a l = Real.pi * A l / n)
    (hsum : ∑ l, a l = Real.pi) : A 0 + A 1 + A 2 = n := by
  have hpi := Real.pi_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fin.sum_univ_three, haA 0, haA 1, haA 2] at hsum
  have h2 : (A 0 : ℝ) + A 1 + A 2 = n := by
    field_simp at hsum
    nlinarith
  exact_mod_cast h2

theorem nrA_of {n : ℕ} (hn : 0 < n) (A : Fin 3 → ℕ) (a : Fin 3 → ℝ) (haA : ∀ l, a l = Real.pi * A l / n)
    (hr : ∀ l, a l ≠ Real.pi / 2) : ∀ l, 2 * A l ≠ n := by
  have hpi := Real.pi_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  intro l h
  apply hr l
  rw [haA l]
  have : (2 * A l : ℝ) = n := by exact_mod_cast h
  field_simp
  linarith

theorem T4pi_of {n : ℕ} (A : Fin 3 → ℕ) (a : Fin 3 → ℝ) (haA : ∀ l, a l = Real.pi * A l / n) (ρ : Equiv.Perm (Fin 3))
    (hρ : T4q ((A (ρ 0) : ℚ) / n) ((A (ρ 1) : ℚ) / n) ((A (ρ 2) : ℚ) / n)) :
    T4pi (a (ρ 0)) (a (ρ 1)) (a (ρ 2)) := by
  unfold T4q at hρ
  unfold T4pi
  have ang : ∀ i, a (ρ i) = Real.pi * ((A (ρ i) : ℝ) / n) := by
    intro i; rw [haA (ρ i)]; ring
  have cast : ∀ i (q : ℚ), ((A (ρ i) : ℚ) / n = q) → (A (ρ i) : ℝ) / n = (q : ℝ) := by
    intro i q h
    have := congrArg (fun x : ℚ => (x : ℝ)) h
    simpa using this
  rw [ang 0, ang 1, ang 2]
  rcases hρ with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · left
    rw [cast 0 _ e0, cast 1 _ e1, cast 2 _ e2]; push_cast
    refine ⟨by ring, by ring, by ring⟩
  · right; left
    rw [cast 0 _ e0, cast 1 _ e1, cast 2 _ e2]; push_cast
    refine ⟨by ring, by ring, by ring⟩
  · right; right; left
    rw [cast 0 _ e0, cast 1 _ e1, cast 2 _ e2]; push_cast
    refine ⟨by ring, by ring, by ring⟩
  · right; right; right
    rw [cast 0 _ e0, cast 1 _ e1, cast 2 _ e2]; push_cast
    refine ⟨by ring, by ring, by ring⟩

set_option maxHeartbeats 1000000 in
theorem thm23_unit {N : ℕ} (C : CongruentRegionDissection N) {H : ℝ} (hH : 0 < H) (hreg : C.region = Rect 1 H) :
    (∃ l, angleAt C.model l = Real.pi / 2) ∨
      ∃ σ : Equiv.Perm (Fin 3), T4pi (angleAt C.model (σ 0)) (angleAt C.model (σ 1)) (angleAt C.model (σ 2)) := by
  classical
  by_cases hr : ∃ l, angleAt C.model l = Real.pi / 2
  · exact Or.inl hr
  right
  push Not at hr
  obtain ⟨n, A, hn, hA, haA, hfam⟩ := conj_data C hH hreg hr
  have hlab : ∀ i k, angleAt (C.tile i) k = (fun l => angleAt C.model l) (tauOf C i k) :=
    fun i k => (tauOf_spec C i k).1
  obtain ⟨h0, hs0⟩ := origin_vertex (R := C.toRegionDissection) (lab := tauOf C)
    (a := fun l => angleAt C.model l) one_pos hH hreg hlab
  have hsumA : A 0 + A 1 + A 2 = n :=
    sumA_of hn A (fun l => angleAt C.model l) haA (angleAt_sum C.model)
  have hnrA : ∀ l, 2 * A l ≠ n := nrA_of hn A (fun l => angleAt C.model l) haA hr
  have htot : ∀ l, ∑ V : ↥(vtx C.toRegionDissection), cnt C.toRegionDissection (tauOf C) V.1 l =
      ∑ V : ↥(vtx C.toRegionDissection), cnt C.toRegionDissection (tauOf C) V.1 0 := by
    intro l
    rw [Finset.sum_coe_sort (vtx C.toRegionDissection) (fun V => cnt C.toRegionDissection (tauOf C) V l),
      Finset.sum_coe_sort (vtx C.toRegionDissection) (fun V => cnt C.toRegionDissection (tauOf C) V 0),
      total_cnt, total_cnt]
  have hconj : ∀ m : ℕ, m.Coprime (4 * n) → m % 4 = 1 → ∃ t : Fin 3 → ℕ,
      ((∀ l, t l = (A l * m) % n) ∨ (∀ l, t l = n - (A l * m) % n)) ∧ ∑ l, t l = n ∧
      (∀ V : ↥(vtx C.toRegionDissection),
        2 * ∑ l, cnt C.toRegionDissection (tauOf C) V.1 l * t l = n ∨
        2 * ∑ l, cnt C.toRegionDissection (tauOf C) V.1 l * t l = 2 * n ∨
        2 * ∑ l, cnt C.toRegionDissection (tauOf C) V.1 l * t l = 4 * n) ∧
      2 * ∑ l, cnt C.toRegionDissection (tauOf C) (⟨0, h0⟩ : ↥(vtx C.toRegionDissection)).1 l * t l = n := by
    intro m hm hm4
    obtain ⟨t, hs, hsum, hV, ho⟩ := hfam m hm hm4
    exact ⟨t, hs, hsum, fun V => hV V.1 V.2, ho⟩
  obtain ⟨ρ, hρ⟩ := thm23_arith (X := ↥(vtx C.toRegionDissection)) n A
    (fun (V : ↥(vtx C.toRegionDissection)) l => cnt C.toRegionDissection (tauOf C) V.1 l) ⟨0, h0⟩ hn hA hsumA
    hnrA htot hconj
  exact ⟨ρ, T4pi_of A (fun l => angleAt C.model l) haA ρ hρ⟩

/-- **Theorem 23 of Laczkovich (1990), congruent tiles, arbitrary rectangle.** -/
theorem thm23_congruent {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = Erdos634.Draft.LaczFormal.Thm21.pgramSet O u w) :
    (∃ l, angleAt C.model l = Real.pi / 2) ∨
      ∃ σ : Equiv.Perm (Fin 3), T4pi (angleAt C.model (σ 0)) (angleAt C.model (σ 1)) (angleAt C.model (σ 2)) := by
  obtain ⟨C', h', hh', hreg', hang⟩ := Erdos634.Laczkovich.L1990Z.normalize_rect C O u w hu hw hperp hreg
  rcases thm23_unit C' hh' hreg' with ⟨l, hl⟩ | ⟨σ, hσ⟩
  · exact Or.inl ⟨l, by rw [← hang]; exact hl⟩
  · exact Or.inr ⟨σ, by simpa only [hang] using hσ⟩

/-- **Witness**: the hypotheses of `thm23_unit` are satisfied by the dissection of the unit square into two right isosceles triangles. -/
theorem witness_thm23 :
    (∃ l, angleAt Erdos634.Laczkovich.L1990Z.sqC.model l = Real.pi / 2) ∨
      ∃ σ : Equiv.Perm (Fin 3), T4pi (angleAt Erdos634.Laczkovich.L1990Z.sqC.model (σ 0))
        (angleAt Erdos634.Laczkovich.L1990Z.sqC.model (σ 1)) (angleAt Erdos634.Laczkovich.L1990Z.sqC.model (σ 2)) :=
  thm23_unit Erdos634.Laczkovich.L1990Z.sqC one_pos Erdos634.Laczkovich.L1990Z.sqC_region

end Erdos634.Laczkovich.L23V

#print axioms Erdos634.Laczkovich.L23V.thm23_unit
#print axioms Erdos634.Laczkovich.L23V.thm23_congruent
#print axioms Erdos634.Laczkovich.L23O.conj_data
#print axioms Erdos634.Laczkovich.L23U.thm23_arith
