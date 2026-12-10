import Mathlib
import Erdos634.Draft.Wk25CollarFinal
import Erdos634.Draft.LaczFormalDCG19Ear87
import Erdos634.Draft.LaczFormalDCG19Ear74
import Erdos634.Draft.LaczFormalDCG19Ear73
import Erdos634.Draft.LaczFormalDCG19Ear72
import Erdos634.Draft.LaczFormalDCG19Ear53
import Erdos634.Draft.LaczFormalIIcWN101

/-!
# Wk27L12Core: Laczkovich (Combinatorica 10 (1990), Lemma 12), the ANALYTIC half: winding numbers of a family of oriented triangles against a simple loop (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Section 2, Lemma 12), Beeson-Zhang.

Printed Lemma 12: if a polygon `P` is decomposed into non-overlapping triangles `Delta_j`, `phi` is a collineation of the set of triangle vertices preserving the orientation of each `Delta_j`, and the
points `phi(V_i)` are the consecutive vertices of a polygon `P'`, then the triangles `Delta_j' = phi(Delta_j)` are non-overlapping and constitute a tiling of `P'`.  The printed proof: the cycles
`d Delta_j'` add up to the cycle `d P'` (this is where the collineation is used), every `Delta_j'` is positively oriented or degenerate, hence the winding numbers `I_j(z) in {0,1}` add up to the winding number
of `P'`, which is `1` on `P'` and `0` outside.

THIS FILE is the second half of that proof, with the first half (the chain identity) taken as the hypothesis `hchain`, stated in the winding-number form it is used in:
`sum_j twP (A_j, B_j, C_j) z = windP Q z` for every `z` off all lines through two points of a finite set `T` containing the vertices.
* `lemma12_core`: for `Q` a simple loop (a polygon, `SimpleLoop`, injective vertices) and triangles `(A_j, B_j, C_j)` with `oriP >= 0` (positive or degenerate), `hchain` implies
  (1) `W01 Q.v`: the winding number of `Q` takes only the values `0, 1` off `Q` (so `Q` is positively oriented; this uses `exists_wind_ne`: a simple loop has a point of winding number `+-1`);
  (2) the closed triangles with `oriP > 0` have pairwise disjoint interiors;
  (3) their union is `loopRegion Q` (the region of the polygon `Q`).
* `twP_cases`: the winding number of a triangle at a generic point (off the three lines): `1` on the open triangle, `0` outside the closed triangle, `0` for a degenerate triangle.
* `exists_wind_ne`, `generic_dense` (generic points are dense: the complement of finitely many lines/points is open dense, by Baire for finitely many closed sets with empty interior).
The chain identity itself is NOT proved here (see `Wk27L12Final` and internal notes for what remains).
-/

namespace Erdos634.Draft.Wk27L12Core

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

/-! ## lines and points -/

/-- the line through `u, v` (the point `u` if `u = v`). -/
def Lset (u v : Plane) : Set Plane := if u = v then {u} else {z | oriP u v z = 0}

theorem Lset_closed (u v : Plane) : IsClosed (Lset u v) := by
  unfold Lset
  split_ifs
  · exact isClosed_singleton
  · exact isClosed_eq (continuous_oriP u v) continuous_const

theorem segment_sub_Lset (u v : Plane) : segment ℝ u v ⊆ Lset u v := by
  intro x hx
  unfold Lset
  split_ifs with h
  · subst h
    rw [segment_same] at hx
    exact hx
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    show oriP u v (a • u + b • v) = 0
    have hb' : b = 1 - a := by linarith
    subst hb'
    unfold oriP
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

theorem Lset_interior (u v : Plane) : interior (Lset u v) = ∅ := by
  unfold Lset
  split_ifs with h
  · exact interior_singleton u
  · apply Set.eq_empty_of_forall_notMem
    intro z hz
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨ε, hε, hb⟩ := hz
    set n : Plane := mkPt (-(v 1 - u 1)) (v 0 - u 0) with hn
    set s : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 with hs
    have hs0 : 0 < s := by
      rcases (add_nonneg (sq_nonneg (v 0 - u 0)) (sq_nonneg (v 1 - u 1))).lt_or_eq with h' | h'
      · exact h'
      · exfalso
        apply h
        have e0 : v 0 - u 0 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
        have e1 : v 1 - u 1 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
        ext i
        fin_cases i
        · simp; linarith
        · simp; linarith
    set t : ℝ := ε / (2 * (‖n‖ + 1)) with ht
    have hn1 : 0 < ‖n‖ + 1 := by positivity
    have ht0 : 0 < t := by positivity
    have hmem : z + t • n ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      rw [ht]
      have : ε / (2 * (‖n‖ + 1)) * ‖n‖ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg n]
      linarith
    have h1 : oriP u v (z + t • n) = 0 := hb hmem
    have h0 : oriP u v z = 0 := hb (Metric.mem_ball_self hε)
    have e : oriP u v (z + t • n) = oriP u v z + t * s := by
      unfold oriP
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn, mkPt_zero, mkPt_one, hs]
      ring
    rw [e, h0] at h1
    have : 0 < t * s := mul_pos ht0 hs0
    linarith

/-- `z` is off all lines through two points of the finite set `T`. -/
def GenP (T : Finset Plane) (z : Plane) : Prop := ∀ a ∈ T, ∀ b ∈ T, z ∉ Lset a b

theorem gen_pairs (F : Finset (Plane × Plane)) :
    IsOpen {z : Plane | ∀ p ∈ F, z ∉ Lset p.1 p.2} ∧ Dense {z : Plane | ∀ p ∈ F, z ∉ Lset p.1 p.2} := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert p F hp ih =>
    have hset : {z : Plane | ∀ q ∈ insert p F, z ∉ Lset q.1 q.2} = (Lset p.1 p.2)ᶜ ∩ {z : Plane | ∀ q ∈ F, z ∉ Lset q.1 q.2} := by
      ext z
      simp [Finset.forall_mem_insert]
    rw [hset]
    have hopen : IsOpen (Lset p.1 p.2)ᶜ := (Lset_closed _ _).isOpen_compl
    have hdense : Dense (Lset p.1 p.2)ᶜ := interior_eq_empty_iff_dense_compl.mp (Lset_interior _ _)
    exact ⟨hopen.inter ih.1, hdense.inter_of_isOpen_left ih.2 hopen⟩

theorem generic_dense (T : Finset Plane) : Dense {z : Plane | GenP T z} := by
  have := (gen_pairs (T ×ˢ T)).2
  convert this using 1
  ext z
  simp [GenP, Finset.mem_product]
  tauto

theorem exists_generic (T : Finset Plane) {O : Set Plane} (hO : IsOpen O) (hne : O.Nonempty) : ∃ z ∈ O, GenP T z := by
  obtain ⟨z, hz, hzO⟩ := (generic_dense T).exists_mem_open hO hne
  exact ⟨z, hzO, hz⟩

theorem gen_not_edge {n : ℕ} [NeZero n] (Q : SimpleLoop n) (T : Finset Plane) (hQ : ∀ i, Q.v i ∈ T) {z : Plane} (hz : GenP T z) :
    z ∉ edgeSetP Q.v := by
  intro h
  unfold edgeSetP at h
  rw [Set.mem_iUnion] at h
  obtain ⟨i, hi⟩ := h
  exact hz _ (hQ i) _ (hQ (i + 1)) (segment_sub_Lset _ _ hi)

/-! ## the winding number of a triangle at a generic point -/

theorem twP_collinear_zero (u v w z : Plane) (α β γ : ℝ) (hab : α ≠ 0 ∨ β ≠ 0)
    (hu : α * u 0 + β * u 1 + γ = 0) (hv : α * v 0 + β * v 1 + γ = 0) (hw : α * w 0 + β * w 1 + γ = 0)
    (hz : α * z 0 + β * z 1 + γ ≠ 0) : twP u v w z = 0 := by
  rw [twP_eq_wind]
  set m : Plane := mkPt (-β) α with hm
  have hm0 : m ≠ 0 := by
    intro h
    have h0 : m 0 = 0 := by rw [h]; rfl
    have h1 : m 1 = 0 := by rw [h]; rfl
    simp [hm] at h0 h1
    rcases hab with h' | h'
    · exact h' h1
    · exact h' h0
  apply Erdos634.Draft.LaczFormal.WN.wind_zero_of_ray _ _ (tC m) (by simpa using hm0)
  intro t ht hmem
  have hmem' : tC (z + t • m) ∈ Erdos634.Draft.LaczFormal.WN.edgeSet ![tC u, tC v, tC w] := by
    have : tC (z + t • m) = tC z + (t : ℂ) * tC m := by
      rw [map_add, map_smul, Complex.real_smul]
    rw [this]; exact hmem
  unfold Erdos634.Draft.LaczFormal.WN.edgeSet at hmem'
  rw [Set.mem_iUnion] at hmem'
  obtain ⟨i, hi⟩ := hmem'
  have hp : ∀ j : Fin 3, ![tC u, tC v, tC w] j = tC (![u, v, w] j) := by
    intro j; fin_cases j <;> rfl
  rw [hp, hp] at hi
  have hi' : z + t • m ∈ segment ℝ (![u, v, w] i) (![u, v, w] (i + 1)) := by
    have := (Erdos634.Draft.LaczFormal.WN.mem_segment_toC (![u, v, w] i) (![u, v, w] (i + 1)) (z + t • m)).2
    exact this (by simpa using hi)
  have hf : ∀ j : Fin 3, α * (![u, v, w] j) 0 + β * (![u, v, w] j) 1 + γ = 0 := by
    intro j; fin_cases j
    · exact hu
    · exact hv
    · exact hw
  obtain ⟨a, b, ha, hb, hab', hy⟩ := hi'
  have e1 := congrArg (fun x : Plane => α * x 0 + β * x 1 + γ) hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm, mkPt_zero, mkPt_one] at e1
  have f1 := hf i
  have f2 := hf (i + 1)
  apply hz
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [e1, f1, f2]

theorem twP_cases (u v w z : Plane) (hA : 0 ≤ oriP u v w) (h1 : z ∉ Lset u v) (h2 : z ∉ Lset v w) (h3 : z ∉ Lset w u) :
    (0 < oriP u v w ∧ ((twP u v w z = 1 ∧ z ∈ openTri u v w) ∨ (twP u v w z = 0 ∧ z ∉ closedTri u v w))) ∨
      (oriP u v w = 0 ∧ twP u v w z = 0) := by
  rcases hA.lt_or_eq with hpos | hzero
  · left
    refine ⟨hpos, ?_⟩
    have hne : ∀ a b c : Plane, 0 < oriP a b c → a ≠ b := by
      intro a b c h hab
      subst hab
      unfold oriP at h
      linarith
    have c1 : 0 < oriP v w u := by rw [oriP_cyc]; exact hpos
    have c2 : 0 < oriP w u v := by rw [oriP_cyc, oriP_cyc]; exact hpos
    have n1 : oriP u v z ≠ 0 := by
      have := h1
      unfold Lset at this
      rw [if_neg (hne _ _ _ hpos)] at this
      exact this
    have n2 : oriP v w z ≠ 0 := by
      have := h2
      unfold Lset at this
      rw [if_neg (hne _ _ _ c1)] at this
      exact this
    have n3 : oriP w u z ≠ 0 := by
      have := h3
      unfold Lset at this
      rw [if_neg (hne _ _ _ c2)] at this
      exact this
    by_cases hall : 0 < oriP u v z ∧ 0 < oriP v w z ∧ 0 < oriP w u z
    · left
      exact ⟨twP_in u v w z hall.1 hall.2.1 hall.2.2, hall⟩
    · right
      have hneg : oriP u v z < 0 ∨ oriP v w z < 0 ∨ oriP w u z < 0 := by
        by_contra hcon
        push Not at hcon
        apply hall
        exact ⟨lt_of_le_of_ne hcon.1 (Ne.symm n1), lt_of_le_of_ne hcon.2.1 (Ne.symm n2), lt_of_le_of_ne hcon.2.2 (Ne.symm n3)⟩
      refine ⟨twP_out u v w z hpos hneg, ?_⟩
      intro hc
      rcases hneg with h | h | h
      · exact absurd hc.1 (not_le.mpr h)
      · exact absurd hc.2.1 (not_le.mpr h)
      · exact absurd hc.2.2 (not_le.mpr h)
  · right
    refine ⟨hzero.symm, ?_⟩
    by_cases huv : u = v
    · by_cases hvw : v = w
      · -- all three equal
        subst huv; subst hvw
        have hzu : z ≠ u := by
          intro h
          apply h1
          unfold Lset
          rw [if_pos rfl]
          exact h
        refine twP_collinear_zero u u u z (z 0 - u 0) (z 1 - u 1) (-(z 0 - u 0) * u 0 - (z 1 - u 1) * u 1) ?_ ?_ ?_ ?_ ?_
        · by_contra hcon
          push Not at hcon
          apply hzu
          ext i
          fin_cases i
          · simp; linarith [hcon.1]
          · simp; linarith [hcon.2]
        · ring
        · ring
        · ring
        · intro hh
          apply hzu
          have : (z 0 - u 0) ^ 2 + (z 1 - u 1) ^ 2 = 0 := by nlinarith [hh]
          ext i
          fin_cases i
          · simp; nlinarith [sq_nonneg (z 0 - u 0), sq_nonneg (z 1 - u 1)]
          · simp; nlinarith [sq_nonneg (z 0 - u 0), sq_nonneg (z 1 - u 1)]
      · -- u = v ≠ w: the line v w
        subst huv
        have hz' : oriP u w z ≠ 0 := by
          have := h2
          unfold Lset at this
          rw [if_neg hvw] at this
          exact this
        refine twP_collinear_zero u u w z (-(w 1 - u 1)) (w 0 - u 0) ((w 1 - u 1) * u 0 - (w 0 - u 0) * u 1) ?_ ?_ ?_ ?_ ?_
        · by_contra hcon
          push Not at hcon
          apply hvw
          ext i
          fin_cases i
          · simp; linarith [hcon.2]
          · simp; linarith [hcon.1]
        · ring
        · ring
        · ring
        · intro hh
          apply hz'
          unfold oriP
          linarith
    · -- u ≠ v: the line u v
      have hz' : oriP u v z ≠ 0 := by
        have := h1
        unfold Lset at this
        rw [if_neg huv] at this
        exact this
      refine twP_collinear_zero u v w z (-(v 1 - u 1)) (v 0 - u 0) ((v 1 - u 1) * u 0 - (v 0 - u 0) * u 1) ?_ ?_ ?_ ?_ ?_
      · by_contra hcon
        push Not at hcon
        apply huv
        ext i
        fin_cases i
        · simp; linarith [hcon.2]
        · simp; linarith [hcon.1]
      · ring
      · ring
      · unfold oriP at hzero
        linarith
      · intro hh
        apply hz'
        unfold oriP
        linarith

/-! ## a simple loop has a point of winding number `+-1` -/

theorem exists_wind_ne {m : ℕ} (Q : SimpleLoop (m + 3)) (hinj : Function.Injective Q.v) :
    ∃ z, z ∉ edgeSetP Q.v ∧ (windP Q.v z = 1 ∨ windP Q.v z = -1) := by
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin (m + 3) => toLex (Q.v i 0, Q.v i 1)) ⟨0, Finset.mem_univ _⟩
  set P1 := rotLoop Q i0 with hP1
  have hinj1 : Function.Injective P1.v := fun a b h => by
    have := hinj (show Q.v (a + i0) = Q.v (b + i0) from h)
    exact add_right_cancel this
  have hlex : ∀ j : Fin (m + 3), (P1.v 0) 0 < (P1.v j) 0 ∨ ((P1.v 0) 0 = (P1.v j) 0 ∧ (P1.v 0) 1 ≤ (P1.v j) 1) := by
    intro j
    have := hmin (j + i0) (Finset.mem_univ _)
    rw [Prod.Lex.le_iff] at this
    show Q.v (0 + i0) 0 < Q.v (j + i0) 0 ∨ (Q.v (0 + i0) 0 = Q.v (j + i0) 0 ∧ Q.v (0 + i0) 1 ≤ Q.v (j + i0) 1)
    rw [zero_add]
    simpa using this
  have hlexN : ∀ j : ℕ, j < m + 3 → (VNL P1 0) 0 < (VNL P1 j) 0 ∨ ((VNL P1 0) 0 = (VNL P1 j) 0 ∧ (VNL P1 0) 1 ≤ (VNL P1 j) 1) := by
    intro j _
    exact hlex (j : Fin (m + 3))
  have hne := nondeg_lexmin' P1 hinj1 hlexN
  rw [Erdos634.Draft.Wk25W01Aux.ear_eq] at hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨z, hz, hw⟩ := Erdos634.Draft.Wk25W01Aux.exists_wind_neg (by omega) P1 hinj1 0 hlex hneg
    refine ⟨z, ?_, Or.inr ?_⟩
    · rwa [hP1, edgeSetP_rot] at hz
    · rw [hP1, windP_rot] at hw; exact hw
  · obtain ⟨z, hz, hw⟩ := Erdos634.Draft.Wk25W01Aux.exists_wind_one (by omega) P1 hinj1 0 hlex hpos
    refine ⟨z, ?_, Or.inl ?_⟩
    · rwa [hP1, edgeSetP_rot] at hz
    · rw [hP1, windP_rot] at hw; exact hw

/-! ## the core -/

theorem lemma12_core {m N : ℕ} (Q : SimpleLoop (m + 3)) (hinj : Function.Injective Q.v)
    (A B C : Fin N → Plane) (hor : ∀ j, 0 ≤ oriP (A j) (B j) (C j))
    (T : Finset Plane) (hA : ∀ j, A j ∈ T) (hB : ∀ j, B j ∈ T) (hC : ∀ j, C j ∈ T) (hQ : ∀ i, Q.v i ∈ T)
    (hchain : ∀ z, GenP T z → ∑ j, twP (A j) (B j) (C j) z = windP Q.v z) :
    W01 Q.v ∧
    (∀ j k, 0 < oriP (A j) (B j) (C j) → 0 < oriP (A k) (B k) (C k) → j ≠ k →
      Disjoint (interior (closedTri (A j) (B j) (C j))) (interior (closedTri (A k) (B k) (C k)))) ∧
    (⋃ j ∈ {j | 0 < oriP (A j) (B j) (C j)}, closedTri (A j) (B j) (C j)) = loopRegion Q := by
  -- values of the triangle windings at generic points
  have hcase : ∀ z, GenP T z → ∀ j, (0 < oriP (A j) (B j) (C j) ∧ ((twP (A j) (B j) (C j) z = 1 ∧ z ∈ openTri (A j) (B j) (C j)) ∨
      (twP (A j) (B j) (C j) z = 0 ∧ z ∉ closedTri (A j) (B j) (C j)))) ∨ (oriP (A j) (B j) (C j) = 0 ∧ twP (A j) (B j) (C j) z = 0) := by
    intro z hz j
    exact twP_cases _ _ _ _ (hor j) (hz _ (hA j) _ (hB j)) (hz _ (hB j) _ (hC j)) (hz _ (hC j) _ (hA j))
  have tnn : ∀ z, GenP T z → ∀ j, 0 ≤ twP (A j) (B j) (C j) z := by
    intro z hz j
    rcases hcase z hz j with ⟨-, h | h⟩ | ⟨-, h⟩
    · rw [h.1]; norm_num
    · rw [h.1]
    · rw [h]
  have sum_nn : ∀ z, GenP T z → 0 ≤ windP Q.v z := by
    intro z hz
    rw [← hchain z hz]
    exact Finset.sum_nonneg (fun j _ => tnn z hz j)
  have two_le : ∀ z, GenP T z → ∀ j k, j ≠ k → 1 ≤ twP (A j) (B j) (C j) z → 1 ≤ twP (A k) (B k) (C k) z → 2 ≤ windP Q.v z := by
    intro z hz j k hjk hj hk
    rw [← hchain z hz]
    have hsub : ({j, k} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => twP (A i) (B i) (C i) z) hsub (fun i _ _ => tnn z hz i)
    rw [Finset.sum_pair hjk] at this
    linarith
  have one_le : ∀ z, GenP T z → ∀ j, 1 ≤ twP (A j) (B j) (C j) z → 1 ≤ windP Q.v z := by
    intro z hz j hj
    rw [← hchain z hz]
    have hsub : ({j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => twP (A i) (B i) (C i) z) hsub (fun i _ _ => tnn z hz i)
    rw [Finset.sum_singleton] at this
    linarith
  -- the sign: W01
  have hs : Erdos634.Draft.LaczFormal.WN.SimplePolyP Q.v := simplePolyP_of_loop Q
  obtain ⟨σ, hσ, hdich⟩ := Erdos634.Draft.LaczFormal.WN.simple_wind_dichotomy_plane hs hinj (by omega)
  have hσ1 : σ = 1 := by
    rcases hσ with h | h
    · exact h
    · exfalso
      obtain ⟨z0, hz0, hw0⟩ := exists_wind_ne Q hinj
      have hwz0 : windP Q.v z0 = -1 := by
        rcases hw0 with h' | h'
        · exfalso
          rcases hdich z0 hz0 with h'' | h''
          · rw [h'] at h''; norm_num at h''
          · rw [h'] at h''; rw [h] at h''; norm_num at h''
        · exact h'
      obtain ⟨ε, hε, hlc⟩ := Erdos634.Draft.LaczFormal4E.windP_locConst Q.v z0 hz0
      obtain ⟨z, hz, hzG⟩ := exists_generic T (Metric.isOpen_ball (x := z0) (ε := ε)) ⟨z0, Metric.mem_ball_self hε⟩
      have := (hlc z (by simpa [Metric.mem_ball] using hz)).2
      have hneg := sum_nn z hzG
      rw [this, hwz0] at hneg
      norm_num at hneg
  subst hσ1
  have W : W01 Q.v := hdich
  -- non-overlap
  have hdisj : ∀ j k, 0 < oriP (A j) (B j) (C j) → 0 < oriP (A k) (B k) (C k) → j ≠ k →
      Disjoint (interior (closedTri (A j) (B j) (C j))) (interior (closedTri (A k) (B k) (C k))) := by
    intro j k hj hk hjk
    rw [interior_closedTri _ _ _ hj, interior_closedTri _ _ _ hk]
    rw [Set.disjoint_left]
    intro y hyj hyk
    have hopen : IsOpen (openTri (A j) (B j) (C j) ∩ openTri (A k) (B k) (C k)) := by
      have o1 : IsOpen (openTri (A j) (B j) (C j)) := by
        rw [← interior_closedTri _ _ _ hj]; exact isOpen_interior
      have o2 : IsOpen (openTri (A k) (B k) (C k)) := by
        rw [← interior_closedTri _ _ _ hk]; exact isOpen_interior
      exact o1.inter o2
    obtain ⟨z, ⟨hzj, hzk⟩, hzG⟩ := exists_generic T hopen ⟨y, hyj, hyk⟩
    have tj : twP (A j) (B j) (C j) z = 1 := by
      rcases hcase z hzG j with ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩
      · exact h
      · exfalso
        apply h
        rw [← interior_closedTri _ _ _ hj] at hzj
        exact interior_subset hzj
      · exact absurd h hj.ne'
    have tk : twP (A k) (B k) (C k) z = 1 := by
      rcases hcase z hzG k with ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩
      · exact h
      · exfalso
        apply h
        rw [← interior_closedTri _ _ _ hk] at hzk
        exact interior_subset hzk
      · exact absurd h hk.ne'
    have h2 := two_le z hzG j k hjk tj.ge tk.ge
    have hz_edge := gen_not_edge Q T hQ hzG
    rcases W z hz_edge with h | h <;> rw [h] at h2 <;> norm_num at h2
  refine ⟨W, hdisj, ?_⟩
  -- cover
  set Swind : Set Plane := {y | y ∉ edgeSetP Q.v ∧ windP Q.v y ≠ 0} with hSwind
  have hloop : loopRegion Q = closure Swind := rfl
  set U' : Set Plane := ⋃ j ∈ {j | 0 < oriP (A j) (B j) (C j)}, closedTri (A j) (B j) (C j) with hU'
  have hU'closed : IsClosed U' := by
    apply Set.Finite.isClosed_biUnion (Set.toFinite _)
    intro j _
    exact isClosed_closedTri _ _ _
  apply Set.Subset.antisymm
  · -- U' ⊆ loopRegion
    intro y hy
    rw [hU', Set.mem_iUnion₂] at hy
    obtain ⟨j, hj, hyj⟩ := hy
    have hj' : 0 < oriP (A j) (B j) (C j) := hj
    have hsub : openTri (A j) (B j) (C j) ⊆ closure {z | z ∈ openTri (A j) (B j) (C j) ∧ GenP T z} := by
      intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hopen : IsOpen (openTri (A j) (B j) (C j) ∩ Metric.ball x ε) := by
        have o1 : IsOpen (openTri (A j) (B j) (C j)) := by
          rw [← interior_closedTri _ _ _ hj']; exact isOpen_interior
        exact o1.inter Metric.isOpen_ball
      obtain ⟨z, ⟨hz1, hz2⟩, hzG⟩ := exists_generic T hopen ⟨x, hx, Metric.mem_ball_self hε⟩
      exact ⟨z, ⟨hz1, hzG⟩, by rw [dist_comm]; exact hz2⟩
    have h1 := closedTri_sub_closure' _ _ _ hj' _ hsub hyj
    have h2 : closure {z | z ∈ openTri (A j) (B j) (C j) ∧ GenP T z} ⊆ closure Swind := by
      apply closure_mono
      rintro z ⟨hzo, hzG⟩
      refine ⟨gen_not_edge Q T hQ hzG, ?_⟩
      have tj : twP (A j) (B j) (C j) z = 1 := by
        rcases hcase z hzG j with ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩
        · exact h
        · exfalso
          apply h
          rw [← interior_closedTri _ _ _ hj'] at hzo
          exact interior_subset hzo
        · exact absurd h hj'.ne'
      have := one_le z hzG j tj.ge
      intro h0
      rw [h0] at this
      norm_num at this
    rw [closure_closure] at h1
    exact h2 h1
  · -- loopRegion ⊆ U'
    rw [hloop]
    apply closure_minimal _ hU'closed
    intro y ⟨hyE, hyW⟩
    have hy1 : windP Q.v y = 1 := by
      rcases W y hyE with h | h
      · exact absurd h hyW
      · exact h
    have hyc : y ∈ closure U' := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hlc⟩ := Erdos634.Draft.LaczFormal4E.windP_locConst Q.v y hyE
      obtain ⟨z, hz, hzG⟩ := exists_generic T (Metric.isOpen_ball (x := y) (ε := min ε δ))
        ⟨y, Metric.mem_ball_self (lt_min hε hδ)⟩
      have hzd : dist z y < min ε δ := by simpa [Metric.mem_ball] using hz
      have hwz : windP Q.v z = 1 := by rw [(hlc z (lt_of_lt_of_le hzd (min_le_right _ _))).2, hy1]
      have hsum := hchain z hzG
      rw [hwz] at hsum
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; norm_num : ∑ i, twP (A i) (B i) (C i) z ≠ 0)
      have hjpos : 0 < oriP (A j) (B j) (C j) := by
        rcases hcase z hzG j with ⟨hp, -⟩ | ⟨-, h⟩
        · exact hp
        · exact absurd h hj
      have hzj : z ∈ closedTri (A j) (B j) (C j) := by
        rcases hcase z hzG j with ⟨-, ⟨-, ho⟩ | ⟨h, -⟩⟩ | ⟨-, h⟩
        · rw [← interior_closedTri _ _ _ hjpos] at ho
          exact interior_subset ho
        · exact absurd h hj
        · exact absurd h hj
      refine ⟨z, ?_, by rw [dist_comm]; exact lt_of_lt_of_le hzd (min_le_left _ _)⟩
      rw [hU', Set.mem_iUnion₂]
      exact ⟨j, hjpos, hzj⟩
    rwa [hU'closed.closure_eq] at hyc

end Erdos634.Draft.Wk27L12Core

#print axioms Erdos634.Draft.Wk27L12Core.twP_cases
#print axioms Erdos634.Draft.Wk27L12Core.exists_wind_ne
#print axioms Erdos634.Draft.Wk27L12Core.lemma12_core
