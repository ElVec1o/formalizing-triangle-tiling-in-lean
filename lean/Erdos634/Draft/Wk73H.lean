import Erdos634.Draft.Wk73C

/-!
# Wk73H: a cheaper final theorem `thm2_of_cover_W2` (own/cross split of the separation test, one-product area test)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2; the generic cover argument is `Wk72J`, which this file re-uses.
Exact products in the tower are the expensive step of the kernel computation (about 40 MB of kernel cache each), so the tests are reorganised without changing what is proved:
* `sepOneW A Wp Wq k = ownOneW A Wp k && crossOneW A Wp Wq k` (`sepOneW_split`, by `rfl`): the conditions on the OWN piece (normal of norm `>= 1`, the piece on the inner side of its own edge) are tested once per piece and edge,
  the conditions on the OTHER piece once per pair.
* `areaOK16b`: `16 s² (2x + t) (Σ λ²) = n R8² (2 - t)` with the common factor outside the sum (`lamSqSum`): one product per piece instead of three.
* `thm2_of_cover_W2`: the same conclusion as `thm2_of_cover_W` from these tests.
-/

namespace Erdos634.Draft.Wk73

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 Erdos634.Draft.Wk72 MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

variable {A : Alg} {α : ℝ}

def ownOneW (A : Alg) (Wp : Fin 4 → A.S × A.S) (k : Fin 4) : Bool :=
  A.nonneg (A.sub (A.add (A.mul (edgeNormalW A Wp k).1 (edgeNormalW A Wp k).1) (A.mul (edgeNormalW A Wp k).2 (edgeNormalW A Wp k).2)) A.one) &&
  (List.finRange 4).all (fun l => A.nonneg (A.sub (dotA A (edgeNormalW A Wp k) (Wp k)) (dotA A (edgeNormalW A Wp k) (Wp l))))

def crossOneW (A : Alg) (Wp Wq : Fin 4 → A.S × A.S) (k : Fin 4) : Bool :=
  (List.finRange 4).all (fun l => A.nonneg (A.sub (dotA A (edgeNormalW A Wp k) (Wq l)) (dotA A (edgeNormalW A Wp k) (Wp k))))

theorem sepOneW_split (A : Alg) (Wp Wq : Fin 4 → A.S × A.S) (k : Fin 4) :
    sepOneW A Wp Wq k = (ownOneW A Wp k && crossOneW A Wp Wq k) := rfl

def ownOKW (A : Alg) (Wp Wq : Fin 4 → A.S × A.S) (e : ℕ) : Bool :=
  if e < 4 then ownOneW A Wp ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩ else ownOneW A Wq ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩

def crossOKW (A : Alg) (Wp Wq : Fin 4 → A.S × A.S) (e : ℕ) : Bool :=
  if e < 4 then crossOneW A Wp Wq ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩ else crossOneW A Wq Wp ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩

theorem sepOKW_split (A : Alg) (Wp Wq : Fin 4 → A.S × A.S) (e : ℕ) :
    sepOKW A Wp Wq e = (ownOKW A Wp Wq e && crossOKW A Wp Wq e) := by
  unfold sepOKW ownOKW crossOKW
  split_ifs <;> rfl

theorem ownOKW_of_lt (A : Alg) (Wp Wq : Fin 4 → A.S × A.S) {e : ℕ} (h : e < 4) (H : ownOneW A Wp ⟨e, h⟩ = true) :
    ownOKW A Wp Wq e = true := by
  unfold ownOKW
  rw [if_pos h]
  have : (⟨e % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = ⟨e, h⟩ := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt h]
  rw [this]; exact H

theorem ownOKW_of_ge (A : Alg) (Wp Wq : Fin 4 → A.S × A.S) {e : ℕ} (h : ¬ e < 4) (h8 : e < 8) (H : ownOneW A Wq ⟨e - 4, by omega⟩ = true) :
    ownOKW A Wp Wq e = true := by
  unfold ownOKW
  rw [if_neg h]
  have : (⟨e % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = ⟨e - 4, by omega⟩ := by
    apply Fin.ext; simp only []; omega
  rw [this]; exact H

/-! ### area with the common factor outside the sum -/

def lamSqSum (A : Alg) {m : ℕ} (pd : Fin m → PDg A) : A.S :=
  (List.finRange m).foldl (fun acc i => A.add acc (A.mul (pd i).lam (pd i).lam)) A.zero

theorem ev_lamSqSum_aux (A : Alg) {m : ℕ} (pd : Fin m → PDg A) (l : List (Fin m)) (acc : A.S) :
    A.ev (l.foldl (fun a i => A.add a (A.mul (pd i).lam (pd i).lam)) acc) = A.ev acc + (l.map (fun i => A.ev (pd i).lam ^ 2)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, A.ev_add, A.ev_mul, List.map_cons, List.sum_cons]
    ring

theorem ev_lamSqSum (A : Alg) {m : ℕ} (pd : Fin m → PDg A) : A.ev (lamSqSum A pd) = ∑ i, A.ev (pd i).lam ^ 2 := by
  unfold lamSqSum
  rw [ev_lamSqSum_aux, A.ev_zero, Fin.sum_univ_def]
  simp

def areaOK16b (C : Ctx A α) (n : ℕ) (R8 : A.S) {m : ℕ} (pd : Fin m → PDg A) : Bool :=
  A.isZero (A.sub (A.mul (A.ofInt 16) (A.mul (A.mul (A.mul C.sE C.sE) (A.add (A.mul (A.ofInt 2) C.xE) C.tE)) (lamSqSum A pd)))
    (A.mul (A.ofInt n) (A.mul (A.mul R8 R8) (A.sub (A.ofInt 2) C.tE))))

/-- the final theorem: `thm2_of_cover_W` with the own/cross split and the one-product area test -/
theorem thm2_of_cover_W2 (n : ℕ) (hn : 3 ≤ n) (C : Ctx A (2 * Real.pi / n)) (R8 : A.S) (hR : A.pos R8 = true) {m : ℕ}
    (pd : Fin m → PDg A) (W : Fin m → Fin 4 → A.S × A.S) (XY : Fin n → A.S × A.S)
    (hpos : ∀ i, A.pos (pd i).lam = true) (hxy : xyOK C n XY = true) (hW : ∀ i, vtxOK C (pd i) (W i) = true)
    (hcont : ∀ i, containOneW A n R8 XY (W i) = true)
    (hsep : ∀ i j : Fin m, i < j → ∃ e, sepOKW A (W i) (W j) e = true) (harea : areaOK16b C n R8 pd = true) :
    Thm2Stmt n := by
  have hl : ∀ i, 0 < A.ev (pd i).lam := fun i => A.pos_sound (hpos i)
  have hR0 := A.pos_sound hR
  have hρ : 0 < A.ev R8 / 8 := by positivity
  have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (interior (Pset C (pd i))) (interior (Pset C (pd j))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨e, he⟩ := hsep i j hlt
      exact sepOKW_sound C (hl i) (hl j) (hW i) (hW j) he
    · obtain ⟨e, he⟩ := hsep j i hlt
      exact (sepOKW_sound C (hl j) (hl i) (hW j) (hW i) he).symm
  have hsub : ∀ i, Pset C (pd i) ⊆ regPoly n (A.ev R8 / 8) := fun i => contain_soundW C (hl i) (hW i) hxy (hcont i)
  have harea' := A.isZero_sound _ harea
  simp only [A.ev_sub, A.ev_mul, A.ev_add, A.ev_ofInt, ev_lamSqSum, C.ev_t, C.ev_s] at harea'
  have hsum := sum_identity_ρ n hn C pd (A.ev R8 / 8) (by
    push_cast at harea'
    have e1 : ∑ i, A.ev (pd i).lam ^ 2 * (2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))
        = (∑ i, A.ev (pd i).lam ^ 2) * ((2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have : ∑ i, A.ev (pd i).lam ^ 2 * (2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))
        = n * A.ev R8 ^ 2 * (2 - 2 * Real.cos (2 * Real.pi / n)) / 16 := by
      rw [e1]
      linarith
    rw [this]
    ring)
  intro ρ' hρ'
  have h0 := thm2_cover_abs n hn C (A.ev R8 / 8) hρ pd hl hsub hdisj hsum
  have hs : 0 < ρ' / (A.ev R8 / 8) := div_pos hρ' hρ
  have := SimTrapDec_smul h0 hs
  rw [regPoly_smul hs, div_mul_cancel₀ _ hρ.ne'] at this
  exact this

end Erdos634.Draft.Wk73
