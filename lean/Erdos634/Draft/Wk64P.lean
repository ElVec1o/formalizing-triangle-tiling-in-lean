import Erdos634.Draft.Wk49D
import Erdos634.Draft.Wk53K
import Erdos634.Draft.Wk50B

/-!
# Wk64P: DCG 19 Theorem 3, the case `gamma = pi / 2`: a polygon with all angles `pi/2` or `3 pi/2` is decomposed into rectangles (atom T3-5)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3 ("Suppose first gamma = pi/2 ... A can be decomposed into rectangles").
* `orth_of_intAngle3`: a corner with interior angle `pi/2` or `3 pi/2` has orthogonal sides;
* `perp_par`, `rect_dirs`: in the plane the sides of a polygon all of whose angles are `pi/2`, `3 pi/2` are alternately parallel to `E = v_1 - v_0` and to `J E` (induction around the loop);
* **`rect_trapDec`**: for `P : SimpleLoop n` with injective vertices and every `intAngle P.v j in {pi/2, 3 pi/2}` there is `k` with `TrapDec (pi/2) (pi/2) (loopRegion P) k`:
  the grid-cell decomposition of `Wk49.region_eq_cells` in the frame `(E, J E)`, each cell a rectangle (`Wk38.lemma6`, the print's `gamma != pi/2` is not needed there).
-/

namespace Erdos634.Draft.Wk64

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk38 Erdos634.Draft.Wk48
open Erdos634.Draft.Wk49 Erdos634.Draft.Wk50 Erdos634.Draft.Wk53 Erdos634.Draft.Wk25Shoe

theorem orth_of_intAngle3 {p V q : Plane} (h : intAngle3 p V q = Real.pi / 2 ∨ intAngle3 p V q = 3 * Real.pi / 2) :
    ⟪p - V, q - V⟫ = 0 := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ cornerAngle p V q := EuclideanGeometry.angle_nonneg p V q
  have h1 : cornerAngle p V q ≤ Real.pi := EuclideanGeometry.angle_le_pi p V q
  have hc : cornerAngle p V q = Real.pi / 2 := by
    unfold intAngle3 at h
    split_ifs at h <;> rcases h with h | h <;> linarith
  have : InnerProductGeometry.angle (p - V) (q - V) = Real.pi / 2 := hc
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr this

theorem perp_par (a b E : Plane) (ha : a ≠ 0) (h : crs a E = 0) (hab : ⟪a, b⟫ = 0) : ⟪b, E⟫ = 0 := by
  rw [inner_eq] at hab ⊢
  unfold crs at h
  have h0 : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply ha
    ext i; fin_cases i
    · exact hc.1
    · exact hc.2
  rcases h0 with h0 | h0
  · have : (b 0 * E 0 + b 1 * E 1) * a 0 = 0 := by linear_combination (b 1) * h + (E 0) * hab
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' h0
  · have : (b 0 * E 0 + b 1 * E 1) * a 1 = 0 := by linear_combination (-(b 0)) * h + (E 1) * hab
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' h0

theorem crs_Jr (b E : Plane) : crs b (Jr E) = ⟪b, E⟫ := by
  rw [inner_eq]; unfold crs; rw [Jr_0, Jr_1]; ring

theorem inner_Jr (b E : Plane) : ⟪b, Jr E⟫ = -crs b E := by
  rw [inner_eq]; unfold crs; rw [Jr_0, Jr_1]; ring

theorem rect_step (a b E : Plane) (ha : a ≠ 0) (hab : ⟪a, b⟫ = 0) (h : crs a E = 0 ∨ crs a (Jr E) = 0) :
    crs b E = 0 ∨ crs b (Jr E) = 0 := by
  rcases h with h | h
  · right
    rw [crs_Jr]
    exact perp_par a b E ha h hab
  · left
    have := perp_par a b (Jr E) ha h hab
    rw [inner_Jr] at this
    linarith

section
variable {n : ℕ} [NeZero n]

theorem rect_dirs (P : SimpleLoop n) (hinj : Function.Injective P.v)
    (hang : ∀ j, intAngle P.v j = Real.pi / 2 ∨ intAngle P.v j = 3 * Real.pi / 2) :
    ∀ i : Fin n, crs (P.v (i + 1) - P.v i) (P.v 1 - P.v 0) = 0 ∨ crs (P.v (i + 1) - P.v i) (Jr (P.v 1 - P.v 0)) = 0 := by
  have hn3 := P.three_le
  have hne : ∀ j : Fin n, P.v (j + 1) - P.v j ≠ 0 := by
    intro j h0
    have h1 : P.v (j + 1) = P.v j := sub_eq_zero.mp h0
    have h2 := hinj h1
    apply fin_one_ne_zero' (M := n) (by omega)
    simpa using h2
  have horth : ∀ j : Fin n, ⟪P.v (j + 1) - P.v j, P.v (j + 1 + 1) - P.v (j + 1)⟫ = 0 := by
    intro j
    have hh := hang (j + 1)
    rw [intAngle_eq] at hh
    have h1 := orth_of_intAngle3 hh
    rw [add_sub_cancel_right] at h1
    have e : P.v j - P.v (j + 1) = -(P.v (j + 1) - P.v j) := by abel
    rw [e, inner_neg_left, neg_eq_zero] at h1
    exact h1
  have key : ∀ k : ℕ, crs (P.v ((k : Fin n) + 1) - P.v (k : Fin n)) (P.v 1 - P.v 0) = 0 ∨
      crs (P.v ((k : Fin n) + 1) - P.v (k : Fin n)) (Jr (P.v 1 - P.v 0)) = 0 := by
    intro k
    induction k with
    | zero =>
      left
      simp only [Nat.cast_zero, zero_add]
      exact Erdos634.Draft.Wk49.crs_self _
    | succ k ih =>
      rw [Nat.cast_succ]
      exact rect_step _ _ _ (hne _) (horth _) ih
  intro i
  have := key i.val
  rwa [Fin.cast_val_eq_self] at this

theorem rect_trapDec (P : SimpleLoop n) (hinj : Function.Injective P.v)
    (hang : ∀ j, intAngle P.v j = Real.pi / 2 ∨ intAngle P.v j = 3 * Real.pi / 2) :
    ∃ k, TrapDec (Real.pi / 2) (Real.pi / 2) (loopRegion P) k := by
  have hn3 := P.three_le
  set E : Plane := P.v 1 - P.v 0 with hE
  have hE0 : E ≠ 0 := by
    intro h0
    have h1 : P.v 1 = P.v 0 := sub_eq_zero.mp h0
    exact fin_one_ne_zero' (M := n) (by omega) (hinj h1)
  have hF0 : Jr E ≠ 0 := by
    intro h0
    apply hE0
    have := norm_Jr E
    rw [h0, norm_zero] at this
    exact norm_eq_zero.mp this.symm
  have hD : crs E (Jr E) ≠ 0 := by
    rw [crs_Jr, real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hE0)
  have hs := rect_dirs P hinj hang
  obtain ⟨F, dec⟩ := frame_dual hD
  have hH := hH_of_sides hD hs
  have hreg : loopRegion P = ⋃ c ∈ goodCells P.v (dual1 E (Jr E)) (dual2 E (Jr E)),
      CC (dual1 E (Jr E)) (dual2 E (Jr E)) c.1.1 c.1.2 c.2.1 c.2.2 := region_eq_cells F hH
  have hm1 : dual1 E (Jr E) ≠ 0 := by
    intro h; have := F.h11; rw [h] at this; simp at this
  have hm2 : dual2 E (Jr E) ≠ 0 := by
    intro h; have := F.h22; rw [h] at this; simp at this
  have hang' : InnerProductGeometry.angle E (Jr E) = Real.pi / 2 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp (inner_Jr_self E)
  rw [hreg]
  refine ⟨_, trapDec_biUnion _ _ ?_ ?_⟩
  · intro c hc
    obtain ⟨hA, hB, _⟩ := mem_goodCells.1 hc
    rw [CC_eq_para F dec hA.2.2.1 hB.2.2.1]
    have ha : 0 < c.1.2 - c.1.1 := sub_pos.2 hA.2.2.1
    have hb : 0 < c.2.2 - c.2.1 := sub_pos.2 hB.2.2.1
    refine Wk38.lemma6 (by positivity) (by positivity) (by ring) (smul_ne_zero ha.ne' hE0) (smul_ne_zero hb.ne' hF0) ?_
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ha, InnerProductGeometry.angle_smul_right_of_pos _ _ hb]
    exact Or.inl hang'
  · intro c hc c' hc' hne
    obtain ⟨hA, hB, _⟩ := mem_goodCells.1 hc
    obtain ⟨hA', hB', _⟩ := mem_goodCells.1 hc'
    refine CC_disjoint hm1 hm2 hA hA' hB hB' ?_
    intro h
    apply hne
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2)

end

end Erdos634.Draft.Wk64
