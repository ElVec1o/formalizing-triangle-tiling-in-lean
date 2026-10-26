import Mathlib
import Erdos634.Draft.LaczFormal23M
import Erdos634.Draft.LaczFormal23L
import Erdos634.Draft.LaczFormal23G
import Erdos634.Draft.LaczFormal23B
import Erdos634.Draft.LaczFormal1990R
import Erdos634.Draft.LaczFormal1990S
import Erdos634.Draft.KConjNormal

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part N: the interface between the geometry and the arithmetic

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 23, pp.296-297), Beeson-Zhang.

(Audit CH3 N1, 2026-10-26: this file holds only the interface lemmas `exists_tile`, `rat_angles`, `common_det`; `conj_data` itself is proved in part O, `LaczFormal23O`.)

Statement of `conj_data` (part O): let `C` be a dissection of the rectangle `[0,1] x [0,H]` into congruent copies of a model with no right angle.  Then
(Lemma 22) the model angles are `pi A_l/n` with natural numbers `0 < A_l < n`, and for every `m` prime to `4n` with `m = 1 (mod 4)` (the
real embedding `psi_m` of the cotangent field, Lemma 8) there is a conjugate dissection, which is again a dissection of a rectangle
by triangles with angles `pi t_l/n`, `t_l = (A_l m) mod n` or `n - (A_l m) mod n` (one sign for all `l`, formula (22)), carrying the SAME
corner multiplicities `cnt V l` at corresponding vertices.  The vertex equations (10)-(12) hold for these angles:
`2 sum_l cnt V l t_l in {n, 2n, 4n}` for every tile vertex `V`, and `= n` at the origin.  Everything else in the proof of Theorem 23 is
arithmetic on these data.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Laczkovich.L23N

open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L1990L (cotFieldOf)
open Erdos634.Laczkovich.L1990S (tauOf tauOf_spec)
open Erdos634.Laczkovich.L23B (cotQ exists_cot_hom)
open Erdos634.Laczkovich.L23F (vtx cnt vertex_sum_mem origin_vertex)
open Erdos634.Laczkovich.L23G (lemma22_labelled)
open Erdos634.Laczkovich.L23I (angleAt_mem sign_sq)
open Erdos634.Laczkovich.L23L
open Erdos634.Laczkovich.L23K (lcot_conj_s)
open Erdos634.Laczkovich.L23M (conj_signed cnt_transport)

theorem exists_tile {N : ℕ} (R : RegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : R.region = Rect W H) : 0 < N := by
  have h0 : (0 : Plane) ∈ Rect W H := by simp [Rect]; exact ⟨hW.le, hH.le⟩
  have hmem : (0 : Plane) ∈ ⋃ i, (R.tile i).carrier := by rw [R.covers, hreg]; exact h0
  obtain ⟨i0, _⟩ := Set.mem_iUnion.mp hmem
  exact Fin.pos i0

theorem rat_angles {N : ℕ} (C : CongruentRegionDissection N) {H : ℝ} (hH : 0 < H) (hreg : C.region = Rect 1 H)
    (hnr : ∀ l, angleAt C.model l ≠ Real.pi / 2) :
    ∃ (n : ℕ) (A : Fin 3 → ℕ), 0 < n ∧ (∀ l, 0 < A l ∧ A l < n) ∧
      (∀ l, angleAt C.model l = Real.pi * A l / n) := by
  have hpi := Real.pi_pos
  have hpos : ∀ l, 0 < angleAt C.model l := fun l => (angleAt_mem _ l).1
  have hsum : ∑ l, angleAt C.model l = Real.pi := angleAt_sum C.model
  have hlab : ∀ i k, angleAt (C.tile i) k = angleAt C.model (tauOf C i k) := fun i k => (tauOf_spec C i k).1
  have rat := lemma22_labelled C.toRegionDissection (tauOf C) (fun l => angleAt C.model l) one_pos hH hreg
    hlab hpos hsum hnr
  choose q hq using rat
  replace hq : ∀ l, angleAt C.model l = (q l : ℝ) * Real.pi := fun l => hq l
  have hqpos : ∀ l, 0 < q l := by
    intro l
    have h1 := hpos l
    rw [hq l] at h1
    have : (0 : ℝ) < (q l : ℝ) := by
      by_contra hh; push Not at hh; nlinarith
    exact_mod_cast this
  obtain ⟨n, hn, A, hA⟩ := exists_common_den q hqpos
  have haA : ∀ l, angleAt C.model l = Real.pi * A l / n := by
    intro l
    rw [hq l, hA l]; push_cast; ring
  refine ⟨n, A, hn, fun l => ⟨?_, ?_⟩, haA⟩
  · have h1 := hpos l
    rw [haA l] at h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < A l := by
      by_contra hh; push Not at hh
      have : Real.pi * A l ≤ 0 := by nlinarith
      have : Real.pi * A l / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hn'.le
      linarith
    exact_mod_cast this
  · have h1 := (angleAt_mem C.model l).2
    rw [haA l] at h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn'] at h1
    have : (A l : ℝ) < n := by nlinarith
    exact_mod_cast this

theorem common_det {F : Type*} [Field F] [CharZero F] {N : ℕ} (hN : 0 < N) (R : RegionDissection N)
    (ι : F →+* ℝ) (c : Fin N → Fin 3 → Fin 2 → F) (hc : ∀ i k v, (R.tile i).pts k v = ι (c i k v))
    (P : ℝ) (hP : ∀ i, |(R.tile i).det| = P) :
    ∃ p : F, ι p = P ∧ ∀ i, Erdos634.KMoment.detc (c i) = p ∨ Erdos634.KMoment.detc (c i) = -p := by
  set t0 : Fin N := ⟨0, hN⟩
  have habs : ∀ i, |ι (Erdos634.KMoment.detc (c i))| = P := fun i => by
    rw [← Erdos634.H1hCT.det_of_coords ι _ _ (hc i)]; exact hP i
  have hrel0 : ∀ i, Erdos634.KMoment.detc (c i) = Erdos634.KMoment.detc (c t0) ∨
      Erdos634.KMoment.detc (c i) = -Erdos634.KMoment.detc (c t0) := by
    intro i
    have h1 : |ι (Erdos634.KMoment.detc (c i))| = |ι (Erdos634.KMoment.detc (c t0))| :=
      (habs i).trans (habs t0).symm
    rcases abs_eq_abs.mp h1 with h | h
    · exact Or.inl (ι.injective h)
    · exact Or.inr (ι.injective (by rw [h, map_neg]))
  rcases le_total 0 (ι (Erdos634.KMoment.detc (c t0))) with hq | hq
  · exact ⟨Erdos634.KMoment.detc (c t0), by rw [← habs t0, abs_of_nonneg hq], hrel0⟩
  · refine ⟨-Erdos634.KMoment.detc (c t0), by rw [← habs t0, abs_of_nonpos hq, map_neg], fun i => ?_⟩
    rcases hrel0 i with h | h
    · exact Or.inr (by rw [h, neg_neg])
    · exact Or.inl h

end Erdos634.Laczkovich.L23N
