import Erdos634.Draft.Wk72H

/-!
# Wk72I: the generic cover theorem: exact tests (containment, separation, area) on pieces over an `Alg` give `Thm2Stmt n`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2 (decomposition of the regular `n`-gon into similar symmetric trapezoids);
the exact chain family `C(n,k)` is OURS (`internal notes`); the structure of the proof (containment + disjoint interiors + area ⇒ union) is that of `Wk56L.octagon_cover`.
`thm2_of_cover`: for `Ctx A (2π/n)`, a polygon apothem `ρE`, pieces `pd : Fin m → PDg A` such that
* every `lam` is strictly positive (`A.pos`),
* every corner satisfies the `n` inequalities `2 ⟪w_k, z⟫ ≤ 2 ρ` (`containOne`, sound sign test `A.nonneg`),
* every pair has a separating edge (`sepOK`),
* `Σ λ² S² (2x + T) = 4 n ρ² (2 - T)` exactly (`areaOK`, exact zero test),
then `Thm2Stmt n`.
-/

namespace Erdos634.Draft.Wk72

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

variable {A : Alg} {α : ℝ}

def containOne (C : Ctx A α) (n : ℕ) (ρE : A.S) (p : PDg A) : Bool :=
  (List.finRange n).all fun k => (List.finRange 4).all fun l =>
    A.nonneg (A.sub (A.mul (A.ofInt 8) ρE) (dotA A (Xd C k, Yd C k) (vtx C p l)))

def areaSum (C : Ctx A α) {m : ℕ} (pd : Fin m → PDg A) : A.S :=
  (List.finRange m).foldl (fun acc i =>
    A.add acc (A.mul (A.mul (A.mul (pd i).lam (pd i).lam) (A.mul C.sE C.sE)) (A.add (A.mul (A.ofInt 2) C.xE) C.tE))) A.zero

def areaOK (C : Ctx A α) (n : ℕ) (ρE : A.S) {m : ℕ} (pd : Fin m → PDg A) : Bool :=
  A.isZero (A.sub (areaSum C pd) (A.mul (A.ofInt (4 * n)) (A.mul (A.mul ρE ρE) (A.sub (A.ofInt 2) C.tE))))

theorem ev_areaSum_aux (C : Ctx A α) {m : ℕ} (pd : Fin m → PDg A) (l : List (Fin m)) (acc : A.S) :
    A.ev (l.foldl (fun a i =>
      A.add a (A.mul (A.mul (A.mul (pd i).lam (pd i).lam) (A.mul C.sE C.sE)) (A.add (A.mul (A.ofInt 2) C.xE) C.tE))) acc) =
    A.ev acc + (l.map (fun i => A.ev (pd i).lam ^ 2 * (A.ev C.sE) ^ 2 * (2 * A.ev C.xE + A.ev C.tE))).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, A.ev_add, A.ev_mul, A.ev_ofInt, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem ev_areaSum (C : Ctx A α) {m : ℕ} (pd : Fin m → PDg A) :
    A.ev (areaSum C pd) = ∑ i, A.ev (pd i).lam ^ 2 * (A.ev C.sE) ^ 2 * (2 * A.ev C.xE + A.ev C.tE) := by
  unfold areaSum
  rw [ev_areaSum_aux, A.ev_zero, Fin.sum_univ_def]
  simp

theorem contain_sound {n : ℕ} (C : Ctx A (2 * Real.pi / n)) {p : PDg A} (hl : 0 < A.ev p.lam) {ρE : A.S}
    (h : containOne C n ρE p = true) : Pset C p ⊆ regPoly n (A.ev ρE) := by
  unfold containOne at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  intro z hz k
  have h1 := side_le C hl (Xd C k, Yd C k) (A.mul (A.ofInt 8) ρE) (fun l => h k l) hz
  simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one, A.ev_mul, A.ev_ofInt, ev_Xd, ev_Yd] at h1
  have e : (k : ℕ) * (2 * Real.pi / n) = 2 * Real.pi * (k : ℕ) / n := by ring
  rw [e] at h1
  rw [inner_eq, wvec_zero, wvec_one]
  push_cast at h1
  linarith

theorem sum_identity (n : ℕ) (hn : 3 ≤ n) (C : Ctx A (2 * Real.pi / n)) (ρE : A.S) {m : ℕ} (pd : Fin m → PDg A)
    (harea : areaOK C n ρE pd = true) :
    ∑ i, A.ev (pd i).lam ^ 2 * Real.sin (2 * Real.pi / n) * (A.ev C.xE + Real.cos (2 * Real.pi / n))
      = n * (A.ev ρE ^ 2 * TT (2 * Real.pi / n)) := by
  obtain ⟨hs, hc⟩ := alpha_facts hn
  have harea' := A.isZero_sound _ harea
  rw [A.ev_sub, ev_areaSum, A.ev_mul, A.ev_ofInt, A.ev_mul, A.ev_mul, A.ev_sub, A.ev_ofInt, C.ev_t, C.ev_s] at harea'
  push_cast at harea'
  have e1 : ∑ i, A.ev (pd i).lam ^ 2 * Real.sin (2 * Real.pi / n) * (A.ev C.xE + Real.cos (2 * Real.pi / n))
      = Real.sin (2 * Real.pi / n) * ∑ i, A.ev (pd i).lam ^ 2 * (A.ev C.xE + Real.cos (2 * Real.pi / n)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ i, A.ev (pd i).lam ^ 2 * (2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))
      = 8 * Real.sin (2 * Real.pi / n) ^ 2 * ∑ i, A.ev (pd i).lam ^ 2 * (A.ev C.xE + Real.cos (2 * Real.pi / n)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e2] at harea'
  rw [e1]
  unfold TT
  field_simp
  nlinarith [harea']

theorem thm2_cover (n : ℕ) (hn : 3 ≤ n) (C : Ctx A (2 * Real.pi / n)) (ρE : A.S) (hρ : 0 < A.ev ρE) {m : ℕ}
    (pd : Fin m → PDg A) (hpos : ∀ i, A.pos (pd i).lam = true) (hcont : ∀ i, containOne C n ρE (pd i) = true)
    (hsep : ∀ i j : Fin m, i < j → ∃ e, sepOK C (pd i) (pd j) e = true) (harea : areaOK C n ρE pd = true) :
    SimTrapDec (regPoly n (A.ev ρE)) := by
  have hl : ∀ i, 0 < A.ev (pd i).lam := fun i => A.pos_sound (hpos i)
  obtain ⟨hs, hc⟩ := alpha_facts hn
  have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (interior (Pset C (pd i))) (interior (Pset C (pd j))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨e, he⟩ := hsep i j hlt
      exact sepOK_sound C (hl i) (hl j) he
    · obtain ⟨e, he⟩ := hsep j i hlt
      exact (sepOK_sound C (hl j) (hl i) he).symm
  have hsub : ∀ i, Pset C (pd i) ⊆ regPoly n (A.ev ρE) := fun i => contain_sound C (hl i) (hcont i)
  have hRc := regPoly_convex n (A.ev ρE)
  have hRcl := regPoly_closed n (A.ev ρE)
  have hPc : ∀ i, Convex ℝ (Pset C (pd i)) := fun i => Pset_convex C (pd i)
  have hPcl : ∀ i, IsClosed (Pset C (pd i)) := fun i => Pset_closed C (hl i)
  have hT := TT_nonneg hn
  have hsum := sum_identity n hn C ρE pd harea
  have hpos_i : ∀ i, 0 ≤ A.ev (pd i).lam ^ 2 * Real.sin (2 * Real.pi / n) * (A.ev C.xE + Real.cos (2 * Real.pi / n)) := by
    intro i
    have := C.x_pos
    have hc0 : 0 < Real.cos (2 * Real.pi / n) := C.cos_pos
    positivity
  -- Σ vol P_i = ofReal (n ρ² T)
  have hA : ∑ i, volume (Pset C (pd i)) = ENNReal.ofReal (n * (A.ev ρE ^ 2 * TT (2 * Real.pi / n))) := by
    simp_rw [volume_Pset C (hl _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hpos_i i), hsum]
  have hB : ∑ _k : Fin n, ENNReal.ofReal (A.ev ρE ^ 2 * TT (2 * Real.pi / n)) =
      ENNReal.ofReal (n * (A.ev ρE ^ 2 * TT (2 * Real.pi / n))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast]
  have hge := volume_regPoly_le hn hρ
  rw [hB] at hge
  have hle : ∑ i, volume (Pset C (pd i)) ≤ volume (regPoly n (A.ev ρE)) := by
    rw [← volume_iUnion_sum hPc hPcl hdisj]
    exact measure_mono (Set.iUnion_subset hsub)
  have hvol : ∑ i, volume (Pset C (pd i)) = volume (regPoly n (A.ev ρE)) :=
    le_antisymm hle (by rw [hA]; exact hge)
  have hfin : volume (regPoly n (A.ev ρE)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hge
  have hcover := cover_of_volume (R := regPoly n (A.ev ρE)) hRc hRcl (regPoly_interior_nonempty n hρ) hfin
    (P := fun i => Pset C (pd i)) hPc hPcl hsub hdisj hvol
  have hx := C.x_pos
  refine SimTrapDec_of_fin (P := fun i => Pset C (pd i)) (c := cMod (2 * Real.pi / n))
    (b := bMod (2 * Real.pi / n) (A.ev C.xE)) (h := 1) one_pos ?_ ?_ (fun i => Pset_simtrap C (hl i)) hcover hdisj
  · unfold bMod; have := C.cos_pos; positivity
  · have : bMod (2 * Real.pi / n) (A.ev C.xE) - 2 * 1 * cMod (2 * Real.pi / n) = A.ev C.xE / Real.sin (2 * Real.pi / n) := by
      unfold bMod cMod; field_simp; ring
    rw [this]; positivity

/-- DCG 19, Thm 2 (geometric half) for `regPoly n`, from exact data -/
theorem thm2_of_cover (n : ℕ) (hn : 3 ≤ n) (C : Ctx A (2 * Real.pi / n)) (ρE : A.S) (hρ : 0 < A.ev ρE) {m : ℕ}
    (pd : Fin m → PDg A) (hpos : ∀ i, A.pos (pd i).lam = true) (hcont : ∀ i, containOne C n ρE (pd i) = true)
    (hsep : ∀ i j : Fin m, i < j → ∃ e, sepOK C (pd i) (pd j) e = true) (harea : areaOK C n ρE pd = true) :
    Thm2Stmt n := by
  intro ρ' hρ'
  have h0 := thm2_cover n hn C ρE hρ pd hpos hcont hsep harea
  have hs : 0 < ρ' / A.ev ρE := div_pos hρ' hρ
  have := SimTrapDec_smul h0 hs
  rw [regPoly_smul hs, div_mul_cancel₀ _ hρ.ne'] at this
  exact this

end Erdos634.Draft.Wk72
