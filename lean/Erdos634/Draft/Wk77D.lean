import Mathlib
import Erdos634.Draft.Wk77A
import Erdos634.Draft.Wk30L43Corner
import Erdos634.Draft.FBGD4Par
import Erdos634.Draft.L32Fan3B

/-!
# Wk77D: a witness for DCG 48 Lemma 4.3 with an INTERIOR normal vertex on the side (2026-11-28)

NOTE, UNAUDITED beyond the build.  No label is raised by this file.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 4.3), Beeson, Beeson-Zhang.

The earlier witnesses (`Wk30L44Wit`, `Wk30L43CornerWit`) satisfied the vertex hypothesis of Lemma 4.3 VACUOUSLY.  Here: the 2 x 1 parallelogram tiling `D4` (4 tiles) with the cell side of length
`wA = (1 + sqrt 13)/2` at the BOTTOM (apex `(1/2, sqrt 3 / 2)`, tile sides `(wA, 1, 2)`, `gamma = pi/3`), and the model relabelled so that `a = wA`.  The bottom side of the parallelogram has the interior
tiling vertex `V = (wA, 0)`, which is normal (counts `(1,1,1)`) and starts no edge of `Gamma_a` (every `a`-side at a bottom vertex runs along the bottom side).  All hypotheses of Lemma 4.3 (i), (ii),
(iii) hold; (ii) is obtained in the geometric form (`Wk77.lemma43_ii_supported`) with TWO supported tiles related by a nonzero translation.  Negative control: the second tile of the left cell is not
supported by the bottom side.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk77D

open FBGD4

noncomputable def ss : ℝ := 1 / 2
noncomputable def tt : ℝ := Real.sqrt 3 / 2
theorem tt_pos : 0 < tt := by unfold tt; positivity
theorem tt_sq : tt ^ 2 = 3 / 4 := by unfold tt; rw [div_pow, sqrt3_sq]; norm_num
theorem wA_gt : 2 < wA := by
  have h := wA_sq
  have h0 := wA_pos
  nlinarith

/-- The tiling `D4` with bottom cell side `wA`. -/
noncomputable def E4 : CongruentRegionDissection (2 + 2) := D4 wA ss tt wA_pos tt_pos
noncomputable def PE : ConvPoly 4 := parPoly (2 * wA) ss tt (mul_pos two_pos wA_pos) tt_pos
theorem E4_region : E4.region = PE.carrier := D4_region wA_pos tt_pos

theorem pts0 (k : Fin 3) : (E4.tile (Fin.castAdd 2 0)).pts k = ![mkPt wA 0, mkPt ss tt, mkPt 0 0] k := by
  unfold E4; rw [tile_l]
  fin_cases k <;> rfl
theorem pts1 (k : Fin 3) : (E4.tile (Fin.castAdd 2 1)).pts k = ![mkPt ss tt, mkPt wA 0, mkPt (wA + ss) tt] k := by
  unfold E4; rw [tile_l]
  fin_cases k <;> rfl
theorem pts2 (k : Fin 3) : (E4.tile (Fin.natAdd 2 0)).pts k = ![mkPt (wA + wA) 0, mkPt (wA + ss) tt, mkPt wA 0] k := by
  unfold E4; rw [tile_r]
  fin_cases k
  · show tau wA (mkPt wA 0) = _; rw [tau_mkPt]; rfl
  · show tau wA (mkPt ss tt) = _; rw [tau_mkPt]; rfl
  · show tau wA (mkPt 0 0) = _; rw [tau_mkPt, add_zero]; rfl
theorem pts3 (k : Fin 3) : (E4.tile (Fin.natAdd 2 1)).pts k = ![mkPt (wA + ss) tt, mkPt (wA + wA) 0, mkPt (wA + (wA + ss)) tt] k := by
  unfold E4; rw [tile_r]
  fin_cases k
  · show tau wA (mkPt ss tt) = _; rw [tau_mkPt]; rfl
  · show tau wA (mkPt wA 0) = _; rw [tau_mkPt]; rfl
  · show tau wA (mkPt (wA + ss) tt) = _; rw [tau_mkPt]; rfl

/-- All four tiles, as a table. -/
noncomputable def tbl : Fin 4 → Fin 3 → Plane :=
  ![![mkPt wA 0, mkPt ss tt, mkPt 0 0], ![mkPt ss tt, mkPt wA 0, mkPt (wA + ss) tt],
    ![mkPt (wA + wA) 0, mkPt (wA + ss) tt, mkPt wA 0], ![mkPt (wA + ss) tt, mkPt (wA + wA) 0, mkPt (wA + (wA + ss)) tt]]

theorem E4_pts (i : Fin (2 + 2)) (k : Fin 3) : (E4.tile i).pts k = tbl i k := by
  have h : ∀ i : Fin (2 + 2), i = Fin.castAdd 2 0 ∨ i = Fin.castAdd 2 1 ∨ i = Fin.natAdd 2 0 ∨ i = Fin.natAdd 2 1 := by decide
  rcases h i with rfl | rfl | rfl | rfl
  · exact pts0 k
  · exact pts1 k
  · exact pts2 k
  · exact pts3 k

theorem model_pts (k : Fin 3) : E4.model.pts k = tbl 0 k := by
  show (pT0 wA ss tt wA_pos tt_pos).pts k = _
  fin_cases k <;> rfl

theorem mk_ne_y {a b c d : ℝ} (h : b ≠ d) : (mkPt a b : Plane) ≠ mkPt c d := pt_ne _ _ _ _ h
theorem mk_ne_x {a b c d : ℝ} (h : a ≠ c) : (mkPt a b : Plane) ≠ mkPt c d := pt_ne' _ _ _ _ h

theorem dsq (a b c d : ℝ) : dist (mkPt a b) (mkPt c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := dist_sq_mkPt _ _ _ _

theorem dist_eq_of_sq {x y z w : Plane} (h : dist x y ^ 2 = dist z w ^ 2) : dist x y = dist z w :=
  (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h

/-- The identity vertex correspondence is distance preserving. -/
theorem hdist (i : Fin (2 + 2)) (k k' : Fin 3) : dist ((E4.tile i).pts k) ((E4.tile i).pts k') = dist (E4.model.pts k) (E4.model.pts k') := by
  rw [E4_pts, E4_pts, model_pts, model_pts]
  apply dist_eq_of_sq
  have h : ∀ i : Fin (2 + 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h i with rfl | rfl | rfl | rfl <;> fin_cases k <;> fin_cases k' <;> simp [tbl, dsq] <;> ring

theorem hang (i : Fin (2 + 2)) (v : Fin 3) : angleAt E4.model v = angleAt (E4.tile i) v := by
  have hd : ∀ a b, dist ((E4.tile i).pts a) ((E4.tile i).pts b) = dist (E4.model.pts a) (E4.model.pts b) := hdist i
  exact (Erdos634.Draft.L32Fan3.angleAt_eq_of_dists (E4.tile i) E4.model (hd 0 1) (hd 1 2) (hd 2 0) v).symm

/-- the relabelled model: `a` is the bottom side `wA`. -/
noncomputable def F4 : CongruentRegionDissection (2 + 2) := relabel E4 (Equiv.swap 0 1)
noncomputable def fidx : Fin (2 + 2) → Equiv.Perm (Fin 3) := relabelIdx (fun _ => 1) (Equiv.swap 0 1)

theorem F4_tile (i : Fin (2 + 2)) : F4.tile i = E4.tile i := rfl
theorem F4_region : F4.region = PE.carrier := E4_region

/-- Regularity of the identity correspondence on `E4`. -/
theorem E4_regc (X : Plane) : cnt E4 (fun _ => 1) X 0 = cnt E4 (fun _ => 1) X 1 := by
  classical
  have key : ∀ i : Fin (2 + 2), tbl i 0 = tbl (![1, 0, 3, 2] i) 1 ∧ ![1, 0, 3, 2] (![1, 0, 3, 2] i : Fin (2 + 2)) = i := by
    intro i
    have h : ∀ i : Fin (2 + 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases h i with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have key' : ∀ i : Fin (2 + 2), tbl i 1 = tbl (![1, 0, 3, 2] i) 0 := by
    intro i
    rw [(key (![1, 0, 3, 2] i)).1, (key i).2]
  unfold cnt
  refine Finset.card_nbij' (fun x => (![1, 0, 3, 2] x.1, (1 : Fin 3))) (fun x => (![1, 0, 3, 2] x.1, (0 : Fin 3))) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    rw [h2, E4_pts] at h1
    exact ⟨by rw [E4_pts, ← (key x.1).1]; exact h1, trivial⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    rw [h2, E4_pts] at h1
    exact ⟨by rw [E4_pts, ← key' x.1]; exact h1, trivial⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
    exact Prod.ext (key x.1).2 hx.2.symm
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
    exact Prod.ext (key x.1).2 hx.2.symm

theorem F4_cnt (X : Plane) (l : Fin 3) : cnt F4 fidx X l = cnt E4 (fun _ => 1) X (Equiv.swap 0 1 l) :=
  relabel_cnt E4 (fun _ => 1) (Equiv.swap 0 1) X l

theorem F4_regc (X : Plane) : cnt F4 fidx X 0 = cnt F4 fidx X 1 := by
  rw [F4_cnt, F4_cnt, Equiv.swap_apply_left, Equiv.swap_apply_right, E4_regc]

theorem F4_hidx : ∀ i k k', dist ((F4.tile i).pts k) ((F4.tile i).pts k') = dist (F4.model.pts (fidx i k)) (F4.model.pts (fidx i k')) :=
  relabel_hidx E4 (fun _ => 1) (Equiv.swap 0 1) (fun i k k' => hdist i k k')

theorem F4_hidxA : ∀ i v, F4.model.angleAt (fidx i v) = (F4.tile i).angleAt v :=
  relabel_hidxA E4 (fun _ => 1) (Equiv.swap 0 1) (fun i v => hang i v)

theorem E4_slen0 : slen E4 0 = 1 := by
  show dist (E4.model.pts 1) (E4.model.pts 2) = 1
  rw [model_pts, model_pts]
  show dist (mkPt ss tt) (mkPt 0 0) = 1
  refine (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).mp ?_
  rw [dsq]; unfold ss; nlinarith [tt_sq]
theorem E4_slen1 : slen E4 1 = wA := by
  show dist (E4.model.pts 2) (E4.model.pts 0) = wA
  rw [model_pts, model_pts]
  show dist (mkPt 0 0) (mkPt wA 0) = wA
  refine (pow_left_inj₀ dist_nonneg wA_pos.le two_ne_zero).mp ?_
  rw [dsq]; ring
theorem E4_slen2 : slen E4 2 = 2 := by
  show dist (E4.model.pts 0) (E4.model.pts 1) = 2
  rw [model_pts, model_pts]
  show dist (mkPt wA 0) (mkPt ss tt) = 2
  refine (pow_left_inj₀ dist_nonneg zero_le_two two_ne_zero).mp ?_
  rw [dsq]; unfold ss; nlinarith [tt_sq, wA_sq]

theorem F4_slen0 : slen F4 0 = wA := by
  unfold F4; rw [relabel_slen, Equiv.swap_apply_left, E4_slen1]
theorem F4_slen1 : slen F4 1 = 1 := by
  unfold F4; rw [relabel_slen, Equiv.swap_apply_right, E4_slen0]
theorem F4_slen2 : slen F4 2 = 2 := by
  unfold F4
  rw [relabel_slen, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), E4_slen2]

theorem F4_notComb : NotComb (slen F4 0) (slen F4 1) (slen F4 2) := by
  rw [F4_slen0, F4_slen1, F4_slen2]; exact wA_notComb

/-- vertices of height zero. -/
theorem bottom_pts (i : Fin (2 + 2)) (k : Fin 3) (h : (E4.tile i).pts k 1 = 0) :
    (E4.tile i).pts k = mkPt 0 0 ∨ (E4.tile i).pts k = mkPt wA 0 ∨ (E4.tile i).pts k = mkPt (wA + wA) 0 := by
  rw [E4_pts] at h ⊢
  have ht := tt_pos.ne'
  have hh : ∀ i : Fin (2 + 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hh i with rfl | rfl | rfl | rfl <;> fin_cases k <;> simp [tbl, mkPt] at h ⊢ <;> exact absurd h ht

theorem y_nonneg (i : Fin (2 + 2)) (k : Fin 3) : 0 ≤ (E4.tile i).pts k 1 := by
  rw [E4_pts]
  have ht := tt_pos.le
  have hh : ∀ i : Fin (2 + 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hh i with rfl | rfl | rfl | rfl <;> fin_cases k <;> simp [tbl, mkPt] <;> exact ht

/-- A tile vertex at distance `wA` from a bottom vertex is a bottom vertex. -/
theorem bottom_a (i i' : Fin (2 + 2)) (k k' : Fin 3) (h0 : (E4.tile i).pts k 1 = 0) (hd : dist ((E4.tile i).pts k) ((E4.tile i').pts k') = wA) :
    (E4.tile i').pts k' 1 = 0 := by
  have h2 : dist ((E4.tile i).pts k) ((E4.tile i').pts k') ^ 2 = wA ^ 2 := by rw [hd]
  have hw := wA_gt
  have hv := bottom_pts i k h0
  have top : (E4.tile i').pts k' 1 = 0 ∨ (E4.tile i').pts k' = mkPt ss tt ∨ (E4.tile i').pts k' = mkPt (wA + ss) tt ∨
      (E4.tile i').pts k' = mkPt (wA + (wA + ss)) tt := by
    rw [E4_pts]
    have hh : ∀ i : Fin (2 + 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases hh i' with rfl | rfl | rfl | rfl <;> fin_cases k' <;> simp [tbl, mkPt]
  rcases top with h | h | h | h
  · exact h
  all_goals
    exfalso
    rcases hv with e | e | e <;> rw [e, h, dsq] at h2 <;> unfold ss at h2 <;> nlinarith [tt_sq, wA_sq]

/-- No edge of `Gamma_a` starts at a bottom point. -/
theorem no_ga_bottom {V : Plane} (hV : V 1 = 0) (H : Plane) : ¬ GaEdge F4.toRegionDissection (slen F4 0) V H := by
  rw [F4_slen0]
  rintro ⟨d, Y, L1, L2, hd, -, W1, W2, hL1, hL2, -, -, hrun⟩
  cases W1 with
  | nil => exact hL1 rfl
  | @cons j1 _ X1 _ M1 S1 W1' =>
  cases W2 with
  | nil => exact hL2 rfl
  | @cons j2 _ X2 _ M2 S2 W2' =>
  have hone : dist V X1 = wA ∨ dist V X2 = wA := by
    rcases hrun with ⟨⟨L', e0, L'', hdec, hne, hall, -⟩, -⟩ | ⟨⟨L', e0, L'', hdec, hne, hall, -⟩, -⟩
    all_goals
      cases L' with
      | nil => exact absurd rfl hne
      | cons x L' =>
        simp only [List.cons_append, List.cons.injEq] at hdec
        have := hall x (by simp)
        rw [← hdec.1] at this
        first | exact Or.inl this | exact Or.inr this
  obtain ⟨k1, f1, g1, hk1, hf1, hfk1, -, -, hpar1, hleft1⟩ := S1
  obtain ⟨k2, f2, g2, hk2, hf2, hfk2, -, -, hpar2, hleft2⟩ := S2
  obtain ⟨c1, hc1, hcw1⟩ := hpar1.smul
  obtain ⟨c2, hc2, hcw2⟩ := hpar2.smul
  have a1 : X1 1 - V 1 = c1 * d.2 := congrArg Prod.snd hcw1
  have a2 : V 1 - X2 1 = c2 * (-d.2) := congrArg Prod.snd hcw2
  rw [hV] at a1 a2
  have hd2 : d.2 = 0 := by
    rcases hone with h | h
    · have hx : X1 1 = 0 := by
        have e1 : (E4.tile j1).pts k1 = V := hk1
        have e2 : (E4.tile j1).pts f1 = X1 := hf1
        have := bottom_a j1 j1 k1 f1 (by rw [e1]; exact hV) (by rw [e1, e2]; exact h)
        rwa [e2] at this
      rw [hx, sub_zero] at a1
      exact (mul_eq_zero.mp a1.symm).resolve_left hc1.ne'
    · have hx : X2 1 = 0 := by
        have e1 : (E4.tile j2).pts f2 = V := hf2
        have e2 : (E4.tile j2).pts k2 = X2 := hk2
        have := bottom_a j2 j2 f2 k2 (by rw [e1]; exact hV) (by rw [e1, e2]; exact h)
        rwa [e2] at this
      rw [hx] at a2
      have : c2 * d.2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hc2.ne'
  have hx1 : X1 1 = 0 := by rw [hd2, mul_zero] at a1; linarith
  have hx2 : X2 1 = 0 := by rw [hd2, neg_zero, mul_zero] at a2; linarith
  have g1n : 0 ≤ (E4.tile j1).pts g1 1 := y_nonneg _ _
  have g2n : 0 ≤ (E4.tile j2).pts g2 1 := y_nonneg _ _
  have l1 : 0 < d.1 * ((E4.tile j1).pts g1 1 - V 1) - d.2 * ((E4.tile j1).pts g1 0 - V 0) := by
    simpa [crs, toV2, F4_tile] using hleft1
  have l2 : 0 < (-d.1) * ((E4.tile j2).pts g2 1 - X2 1) - (-d.2) * ((E4.tile j2).pts g2 0 - X2 0) := by
    simpa [crs, toV2, neg2, F4_tile] using hleft2
  rw [hd2, hV] at l1
  rw [hd2, hx2] at l2
  simp only [zero_mul, sub_zero, neg_zero] at l1 l2
  rcases lt_trichotomy d.1 0 with h | h | h
  · exact absurd l1 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h.le g1n))
  · rw [h, zero_mul] at l1; exact lt_irrefl _ l1
  · exact absurd l2 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) g2n))

/-- counts at the interior bottom vertex `(wA, 0)`: one corner of each type. -/
theorem E4_cnt_mid (l : Fin 3) : cnt E4 (fun _ => 1) (mkPt wA 0) l = 1 := by
  classical
  have hw := wA_gt
  have ht := tt_pos.ne'
  have char : ∀ (i : Fin (2 + 2)) (k : Fin 3), tbl i k = mkPt wA 0 ↔ (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) ∨ (i = 2 ∧ k = 2) := by
    intro i k
    have hh : ∀ i : Fin (2 + 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have n0 : (mkPt 0 0 : Plane) ≠ mkPt wA 0 := mk_ne_x (by linarith)
    have n1 : (mkPt ss tt : Plane) ≠ mkPt wA 0 := mk_ne_y ht
    have n2 : (mkPt (wA + ss) tt : Plane) ≠ mkPt wA 0 := mk_ne_y ht
    have n3 : (mkPt (wA + wA) 0 : Plane) ≠ mkPt wA 0 := mk_ne_x (by linarith)
    have n4 : (mkPt (wA + (wA + ss)) tt : Plane) ≠ mkPt wA 0 := mk_ne_y ht
    rcases hh i with rfl | rfl | rfl | rfl <;> fin_cases k <;> simp [tbl, n0, n1, n2, n3, n4] <;> decide
  have : (Finset.univ.filter (fun p : Fin (2 + 2) × Fin 3 => (E4.tile p.1).pts p.2 = mkPt wA 0 ∧ (1 : Equiv.Perm (Fin 3)) p.2 = l)) =
      {(![0, 1, 2] l, l)} := by
    ext ⟨i, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Equiv.Perm.coe_one, id_eq, Prod.mk.injEq, E4_pts, char]
    constructor
    · rintro ⟨h, rfl⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      fin_cases k
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  unfold cnt
  rw [this, Finset.card_singleton]

theorem PE_v0 : PE.v 0 = mkPt 0 0 := rfl
theorem PE_v1 : PE.v (0 + 1) = mkPt (2 * wA) 0 := rfl

theorem bottom_param {V : Plane} {t : ℝ} (h : V = (1 - t) • PE.v 0 + t • PE.v (0 + 1)) : V = mkPt (t * (2 * wA)) 0 := by
  rw [h, PE_v0, PE_v1]
  ext n; fin_cases n <;> simp [mkPt]

/-- the vertex hypothesis of Lemma 4.3 on the bottom side. -/
theorem F4_hnormal : ∀ V : Plane, (∃ j k, (F4.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • PE.v 0 + t • PE.v (0 + 1)) →
    (cnt F4 fidx V 0 = cnt F4 fidx V 1 ∧ cnt F4 fidx V 0 = cnt F4 fidx V 2) ∧ ∀ H', ¬ GaEdge F4.toRegionDissection (slen F4 0) V H' := by
  intro V ⟨j, k, hjk⟩ ⟨t, ht0, ht1, hV⟩
  have hV' := bottom_param hV
  have hy : V 1 = 0 := by rw [hV']; simp
  have hx : V 0 = t * (2 * wA) := by rw [hV']; simp
  have hw := wA_gt
  have hmid : V = mkPt wA 0 := by
    have e : (E4.tile j).pts k = V := hjk
    rcases bottom_pts j k (by rw [e]; exact hy) with h | h | h
    · exfalso
      rw [e] at h; rw [h] at hx; simp only [mkPt_zero] at hx
      nlinarith [mul_pos ht0 (by linarith : (0:ℝ) < 2 * wA)]
    · rw [← e]; exact h
    · exfalso
      rw [e] at h; rw [h] at hx; simp only [mkPt_zero] at hx
      nlinarith [mul_pos (sub_pos.mpr ht1) (by linarith : (0:ℝ) < 2 * wA)]
  refine ⟨?_, fun H' => no_ga_bottom hy H'⟩
  rw [hmid, F4_cnt, F4_cnt, F4_cnt, E4_cnt_mid, E4_cnt_mid, E4_cnt_mid]
  exact ⟨rfl, rfl⟩

theorem mid_is_interior_vertex : (∃ j k, (F4.tile j).pts k = mkPt wA 0) ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ mkPt wA 0 = (1 - t) • PE.v 0 + t • PE.v (0 + 1) := by
  refine ⟨⟨Fin.castAdd 2 0, 0, ?_⟩, 1 / 2, by norm_num, by norm_num, ?_⟩
  · rw [F4_tile, pts0]; rfl
  · rw [PE_v0, PE_v1]; ext n; fin_cases n <;> simp [mkPt]

theorem mem_side {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 * wA) : mkPt x 0 ∈ PE.sideSet 0 := by
  have hw := wA_gt
  have h2 : (0:ℝ) < 2 * wA := by linarith
  refine ⟨1 - x / (2 * wA), x / (2 * wA), ?_, div_nonneg h0 h2.le, by ring, ?_⟩
  · rw [sub_nonneg, div_le_one h2]; exact h1
  · rw [PE_v0, PE_v1]
    have := wA_pos.ne'
    ext n; fin_cases n <;> simp [mkPt] <;> field_simp

theorem supp0 : Wk77.Supported F4.toRegionDissection PE 0 (Fin.castAdd 2 0) (mkPt 0 0) (mkPt wA 0) :=
  ⟨step1 wA_pos tt_pos, mem_side le_rfl (by linarith [wA_pos]), mem_side wA_pos.le (by linarith [wA_pos])⟩

theorem supp1 : Wk77.Supported F4.toRegionDissection PE 0 (Fin.natAdd 2 0) (mkPt wA 0) (mkPt (2 * wA) 0) :=
  ⟨step2 wA_pos tt_pos, mem_side wA_pos.le (by linarith [wA_pos]), mem_side (by linarith [wA_pos]) le_rfl⟩

theorem ty0 : TyAt F4 fidx (Fin.castAdd 2 0) (mkPt 0 0) 2 ∧ TyAt F4 fidx (Fin.castAdd 2 0) (mkPt wA 0) 1 := by
  have hw := wA_gt
  have ht := tt_pos.ne'
  constructor
  · intro k hk
    rw [F4_tile, pts0] at hk
    fin_cases k
    · exact absurd hk (mk_ne_x (by linarith))
    · exact absurd hk (mk_ne_y ht)
    · show (Equiv.swap (0 : Fin 3) 1).symm 2 = 2
      decide
  · intro k hk
    rw [F4_tile, pts0] at hk
    fin_cases k
    · show (Equiv.swap (0 : Fin 3) 1).symm 0 = 1
      decide
    · exact absurd hk (mk_ne_y ht)
    · exact absurd hk (mk_ne_x (by linarith))

/-- **Witness for all of Lemma 4.3 with an interior normal vertex on the side.**  All hypotheses of (i), (ii), (iii) hold on the bottom side of `F4`; two supported tiles differ by the nonzero
translation `(wA, 0)`; the bottom side has length `2 a`. -/
theorem lemma43_interior_witness :
    ((cnt F4 fidx (PE.v 0) 2 = 0 ∧ 1 ≤ cnt F4 fidx (PE.v 0) 0) ∨ (cnt F4 fidx (PE.v (0 + 1)) 2 = 0 ∧ 1 ≤ cnt F4 fidx (PE.v (0 + 1)) 0)) ∧
    (F4.tile (Fin.natAdd 2 0)).carrier = (fun x => x + (mkPt wA 0 - mkPt 0 0)) '' (F4.tile (Fin.castAdd 2 0)).carrier ∧
    (mkPt wA 0 - mkPt 0 0 : Plane) ≠ 0 ∧
    (∃ m : ℕ, 0 < m ∧ PE.side 0 = m * slen F4 0) ∧
    ¬ ((cnt F4 fidx (PE.v 0) 0 = 1 ∧ cnt F4 fidx (PE.v 0) 1 = 1 ∧ cnt F4 fidx (PE.v 0) 2 = 0) ∧
       (cnt F4 fidx (PE.v (0 + 1)) 0 = 1 ∧ cnt F4 fidx (PE.v (0 + 1)) 1 = 1 ∧ cnt F4 fidx (PE.v (0 + 1)) 2 = 0)) := by
  have h2 := Wk77.lemma43_ii_supported F4 PE F4_region fidx F4_hidx F4_hidxA F4_regc F4_notComb 0 F4_hnormal supp0 (a := 2) (b := 1)
    (Or.inr ⟨rfl, rfl⟩) ty0.1 ty0.2
  refine ⟨Wk30L43C.lemma43_i_poly_print F4 PE F4_region fidx F4_hidx F4_hidxA F4_regc F4_notComb 0 F4_hnormal,
    (h2.1 _ _ _ supp1).2, ?_, h2.2, ?_⟩
  · intro h
    rw [sub_eq_zero] at h
    exact mk_ne_x wA_pos.ne' h
  · exact Wk30L43C.lemma43_iii_poly_print F4 PE F4_region fidx F4_hidx F4_hidxA F4_regc F4_notComb 0 F4_hnormal
      (fun H' => no_ga_bottom (by rw [PE_v0]; simp) H') (fun H' => no_ga_bottom (by rw [PE_v1]; simp) H')

/-- **Negative control**: the second tile of the left cell is not supported by the bottom side. -/
theorem not_supported_tile1 : ¬ Wk77.SupportedBy F4.toRegionDissection PE 0 (Fin.castAdd 2 1) := by
  rintro ⟨U, V, ⟨k, f, g, hk, hf, hfk, -⟩, hU, hV⟩
  have side_y : ∀ Z ∈ PE.sideSet 0, Z 1 = 0 := by
    intro Z hZ
    obtain ⟨a, b, -, -, -, rfl⟩ := hZ
    rw [PE_v0, PE_v1]; simp [mkPt]
  have only : ∀ m : Fin 3, (E4.tile (Fin.castAdd 2 1)).pts m 1 = 0 → m = 1 := by
    intro m hm
    rw [pts1] at hm
    fin_cases m
    · simp [mkPt] at hm; exact absurd hm tt_pos.ne'
    · rfl
    · simp [mkPt] at hm; exact absurd hm tt_pos.ne'
  have h1 : (E4.tile (Fin.castAdd 2 1)).pts k = U := hk
  have h2 : (E4.tile (Fin.castAdd 2 1)).pts f = V := hf
  have e1 := only k (by rw [h1]; exact side_y U hU)
  have e2 := only f (by rw [h2]; exact side_y V hV)
  exact hfk (e2.trans e1.symm)

end Wk77D
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Wk77D.lemma43_interior_witness
#print axioms Erdos634.Draft.LaczFormal.RG.Wk77D.not_supported_tile1
