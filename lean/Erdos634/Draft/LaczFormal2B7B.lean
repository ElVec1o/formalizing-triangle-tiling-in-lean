import Mathlib
import Erdos634.Draft.LaczFormal2B7A
import Erdos634.Draft.LaczFormal32e1

/-!
# DCG 48 (2012), Lemma 3.8, part B: rectangle data of a `PolyTiling N 4`, and the vertex equation `m α = s π/2`, `s ≤ 4`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Sect. 2 (1)-(4), Lemma 3.8), Beeson-Zhang.
`rect_*`: a `PolyTiling N 4` with `v0 + v2 = v1 + v3` and a right angle at `v0` is a rectangle (all four angles `π/2`, `w ⊥ u`, opposite sides equal).
`exists_ms`: for an irregular tiling (w.r.t. `idx`) of a rectangle, with the right angle of the model at `j` and `L, S` the other vertices,
there are `m > 0`, `s ≤ 4` with `m · angle(L) = s π/2`.  This is the printed step "there is an equation pα+qβ+rγ=δ with p>q": the `p>q` is
obtained from the counting identity (4) (`sum_cnt_vtx`: Σp = Σq) since `p ≠ q` somewhere.
-/

open scoped Classical BigOperators
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
open Erdos634.Laczkovich.L2B7A

namespace Erdos634.Draft.LaczFormal.RG

variable {N : ℕ}

theorem l2b7_ang_of_inner (a b : Plane) (h : a 0 * b 0 + a 1 * b 1 = 0) : InnerProductGeometry.angle a b = Real.pi / 2 :=
  (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two a b).mp (by rw [inner_plane]; exact h)

theorem l2b7_perp (T : PolyTiling N 4) (h0 : T.P.angle 0 = Real.pi / 2) :
    (T.P.v 1 - T.P.v 0) 0 * (T.P.v 3 - T.P.v 0) 0 + (T.P.v 1 - T.P.v 0) 1 * (T.P.v 3 - T.P.v 0) 1 = 0 := by
  have hA : T.P.angle 0 = InnerProductGeometry.angle (T.P.v 1 - T.P.v 0) (T.P.v 3 - T.P.v 0) := by
    rw [InnerProductGeometry.angle_comm]; rfl
  rw [hA] at h0
  have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr h0
  rwa [inner_plane] at this

theorem l2b7_v2 (T : PolyTiling N 4) (hpg : T.P.v 0 + T.P.v 2 = T.P.v 1 + T.P.v 3) (c : Fin 2) :
    T.P.v 2 c = T.P.v 1 c + T.P.v 3 c - T.P.v 0 c := by
  have := congrArg (fun x : Plane => x c) hpg
  simp at this
  linarith

theorem l2b7_angles (T : PolyTiling N 4) (hpg : T.P.v 0 + T.P.v 2 = T.P.v 1 + T.P.v 3) (h0 : T.P.angle 0 = Real.pi / 2) :
    ∀ i, T.P.angle i = Real.pi / 2 := by
  have hp := l2b7_perp T h0
  have e0 := l2b7_v2 T hpg 0
  have e1 := l2b7_v2 T hpg 1
  simp only [PiLp.sub_apply] at hp
  intro i
  fin_cases i
  · exact h0
  · show InnerProductGeometry.angle (T.P.v 0 - T.P.v 1) (T.P.v 2 - T.P.v 1) = _
    apply l2b7_ang_of_inner
    simp only [PiLp.sub_apply]
    rw [e0, e1]
    linear_combination (-1 : ℝ) * hp
  · show InnerProductGeometry.angle (T.P.v 1 - T.P.v 2) (T.P.v 3 - T.P.v 2) = _
    apply l2b7_ang_of_inner
    simp only [PiLp.sub_apply]
    rw [e0, e1]
    linear_combination hp
  · show InnerProductGeometry.angle (T.P.v 2 - T.P.v 3) (T.P.v 0 - T.P.v 3) = _
    apply l2b7_ang_of_inner
    simp only [PiLp.sub_apply]
    rw [e0, e1]
    linear_combination (-1 : ℝ) * hp

theorem l2b7_side1 (T : PolyTiling N 4) (hpg : T.P.v 0 + T.P.v 2 = T.P.v 1 + T.P.v 3) : T.P.side 1 = T.P.side 3 := by
  have e : T.P.v 1 - T.P.v 2 = T.P.v 0 - T.P.v 3 := by
    ext c
    have := l2b7_v2 T hpg c
    simp only [PiLp.sub_apply]
    linarith
  show dist (T.P.v 1) (T.P.v 2) = dist (T.P.v 3) (T.P.v 0)
  rw [dist_eq_norm, dist_comm (T.P.v 3), dist_eq_norm, e]

theorem l2b7_side0 (T : PolyTiling N 4) : ‖T.P.v 1 - T.P.v 0‖ = T.P.side 0 := by
  rw [← dist_eq_norm, ConvPoly.side, dist_comm]; rfl

theorem l2b7_side3 (T : PolyTiling N 4) : ‖T.P.v 3 - T.P.v 0‖ = T.P.side 3 := by
  rw [← dist_eq_norm, ConvPoly.side]; rfl

theorem l2b7_ne (T : PolyTiling N 4) : T.P.v 1 - T.P.v 0 ≠ 0 ∧ T.P.v 3 - T.P.v 0 ≠ 0 := by
  have hD : 0 < cross2 (T.P.v 1 - T.P.v 0) (T.P.v 3 - T.P.v 0) := by
    have := T.P.left 0 3 (by decide) (by decide)
    simpa using this
  constructor
  · intro h; rw [h] at hD; simp [cross2] at hD
  · intro h; rw [h] at hD; simp [cross2] at hD

theorem l2b7_irr_pair {C : CongruentRegionDissection N} {idx : Fin N → Equiv.Perm (Fin 3)} (hirr : IrregularIdx C idx)
    (a b : Fin 3) (hab : a ≠ b) : ∃ X, cntR C idx X a ≠ cntR C idx X b := by
  have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
    revert a b; decide
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hirr.1
  · obtain ⟨X, hX⟩ := hirr.1; exact ⟨X, Ne.symm hX⟩
  · exact hirr.2.1
  · obtain ⟨X, hX⟩ := hirr.2.1; exact ⟨X, Ne.symm hX⟩
  · exact hirr.2.2
  · obtain ⟨X, hX⟩ := hirr.2.2; exact ⟨X, Ne.symm hX⟩

theorem l2b7_exists_vertex_gt (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (L S : Fin 3)
    (hne : ∃ X, cntR D idx X L ≠ cntR D idx X S) :
    ∃ X ∈ vtxSet D.toRegionDissection, cnt D idx X S < cnt D idx X L := by
  classical
  obtain ⟨X0, hX0⟩ := hne
  rw [← cnt_eq_cntR', ← cnt_eq_cntR'] at hX0
  have hv0 : X0 ∈ vtxSet D.toRegionDissection := mem_vtx_of_cnt_ne D idx hX0
  by_contra hno
  push_neg at hno
  have hlt : ∑ v ∈ vtxSet D.toRegionDissection, cnt D idx v L < ∑ v ∈ vtxSet D.toRegionDissection, cnt D idx v S :=
    Finset.sum_lt_sum (fun v hv => hno v hv) ⟨X0, hv0, lt_of_le_of_ne (hno X0 hv0) hX0⟩
  rw [sum_cnt_vtx D idx L, sum_cnt_vtx D idx S] at hlt
  exact lt_irrefl _ hlt

theorem l2b7_exists_ms (T : PolyTiling N 4) (hrect : ∀ i, T.P.angle i = Real.pi / 2)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v)
    (hirr : IrregularIdx T.C idx) (L S j : Fin 3) (hLS : L ≠ S) (hLj : L ≠ j) (hSj : S ≠ j)
    (hj : angleAt T.C.model j = Real.pi / 2) :
    ∃ m s : ℕ, 0 < m ∧ s ≤ 4 ∧ (m : ℝ) * angleAt T.C.model L = s * Real.pi / 2 := by
  classical
  set D := T.C with hD
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ T.P T.region_eq
  obtain ⟨X, hXv, hlt⟩ := l2b7_exists_vertex_gt D idx L S (l2b7_irr_pair hirr L S hLS)
  have hvert : ∃ j' k, (D.tile j').pts k = X := mem_vtxSet.mp hXv
  have hreg : D.region = T.P.carrier := T.region_eq
  obtain ⟨d, hd, hA⟩ : ∃ d : ℕ, d ≤ 4 ∧ Asum D idx X = d * Real.pi / 2 := by
    rcases vertex_A D T.P hreg idx hidxA hvert with ⟨-, h | h⟩ | ⟨-, h | ⟨k, -, h⟩⟩
    · exact ⟨4, le_refl _, by rw [h]; push_cast; ring⟩
    · exact ⟨2, by norm_num, by rw [h]; push_cast; ring⟩
    · exact ⟨2, by norm_num, by rw [h]; push_cast; ring⟩
    · exact ⟨1, by norm_num, by rw [h, hrect]; push_cast; ring⟩
  have hAs : Asum D idx X = (cnt D idx X L : ℝ) * angleAt D.model L + (cnt D idx X S : ℝ) * angleAt D.model S +
      (cnt D idx X j : ℝ) * angleAt D.model j := by
    unfold Asum
    exact sum3_perm (fun l => (cnt D idx X l : ℝ) * D.model.angleAt l) L S j hLS hLj hSj
  have hpair := angle_pair_sum D.model L S j hLS hLj hSj hj
  have hpos : 0 < angleAt D.model L := angleAt_pos' _ _
  have hpi := Real.pi_pos
  have hSeq : angleAt D.model S = Real.pi / 2 - angleAt D.model L := by linarith
  have key : ((cnt D idx X L - cnt D idx X S : ℕ) : ℝ) * angleAt D.model L =
      ((d : ℝ) - cnt D idx X S - cnt D idx X j) * Real.pi / 2 := by
    rw [Nat.cast_sub hlt.le]
    rw [hAs, hj, hSeq] at hA
    linear_combination hA
  have hmpos : 0 < cnt D idx X L - cnt D idx X S := Nat.sub_pos_of_lt hlt
  have hspos : (0 : ℝ) < (d : ℝ) - cnt D idx X S - cnt D idx X j := by
    have h1 : (0 : ℝ) < ((cnt D idx X L - cnt D idx X S : ℕ) : ℝ) := by exact_mod_cast hmpos
    have h2 := mul_pos h1 hpos
    rw [key] at h2
    by_contra hc
    push_neg at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hpi.le
    linarith
  have hint : (0 : ℤ) < (d : ℤ) - cnt D idx X S - cnt D idx X j := by exact_mod_cast hspos
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hint.le
  refine ⟨cnt D idx X L - cnt D idx X S, s, hmpos, by omega, ?_⟩
  have hsR : ((d : ℝ) - cnt D idx X S - cnt D idx X j) = s := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hs
    push_cast at this
    linarith
  rw [key, hsR]

end Erdos634.Draft.LaczFormal.RG
