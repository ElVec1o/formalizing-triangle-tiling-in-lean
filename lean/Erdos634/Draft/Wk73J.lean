import Erdos634.Draft.Wk73I

/-!
# Wk73J: ring symmetry for the positivity and area tests, per-corner vertex tests, and `thm2_of_cover_W3`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2; the chain tilings `C(n, k)` are OURS (`internal notes`).
The `m = n (k+1)` pieces of `C(n, k)` come in `k + 1` rings of `n` rotated copies with the same scale `λ`.  Exact products in the tower are the expensive step of the kernel computation, so
* `ringEqOK`: `λ_i = λ_{⌊i/n⌋ n}` (an exact zero test, no product),
* positivity and the area sum are then tested on the `k + 1` representatives only (`ringSum`, `sum_ring`),
* `vtxOKxk`: the corner test one corner at a time (the whole piece is `vtxOK_of_xk`),
* `thm2_of_cover_W3`: the final theorem with the positivity and the area identity as REAL hypotheses (provable from the ring tests; see `areaR_of_ring`).
-/

namespace Erdos634.Draft.Wk73

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 Erdos634.Draft.Wk72 MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

variable {A : Alg} {α : ℝ}

/-! ### per-corner vertex test -/

def vtxOKxk {B : Alg} (C : Ctx (fastAlg B) α) (p : PDg (fastAlg B)) (W : Fin 4 → (fastAlg B).S × (fastAlg B).S) (k : Fin 4) : Bool :=
  B.isZero ((fastAlg B).sub (W k).1 (vtx C p k).1).e && B.isZero ((fastAlg B).sub (W k).2 (vtx C p k).2).e

theorem vtxOK_of_xk {B : Alg} {C : Ctx (fastAlg B) α} {p : PDg (fastAlg B)} {W : Fin 4 → (fastAlg B).S × (fastAlg B).S}
    (h : ∀ k : Fin 4, vtxOKxk C p W k = true) : vtxOK C p W = true := by
  unfold vtxOK
  simp only [List.all_eq_true, Bool.and_eq_true]
  intro k _
  have hk := h k
  unfold vtxOKxk at hk
  simp only [Bool.and_eq_true] at hk
  exact ⟨fast_isZero_of_exact hk.1, fast_isZero_of_exact hk.2⟩

/-! ### ring sums -/

theorem sum_ring (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    ∀ R : ℕ, ∑ i ∈ Finset.range (n * R), g (i / n) = n * ∑ r ∈ Finset.range R, g r
  | 0 => by simp
  | R + 1 => by
    have key : ∀ j, j ≤ n → ∑ i ∈ Finset.range (n * R + j), g (i / n) = n * ∑ r ∈ Finset.range R, g r + j * g R := by
      intro j
      induction j with
      | zero =>
        intro _
        simpa using sum_ring g n hn R
      | succ j ih =>
        intro hj
        rw [← add_assoc, Finset.sum_range_succ, ih (by omega)]
        have hd : (n * R + j) / n = R := by
          rw [Nat.mul_add_div hn R j, Nat.div_eq_of_lt (by omega)]; simp
        rw [hd]
        push_cast
        ring
    have := key n le_rfl
    rw [show n * (R + 1) = n * R + n by ring, this, Finset.sum_range_succ]
    ring

def lamN (A : Alg) {m : ℕ} (pd : Fin m → PDg A) (i : ℕ) : A.S := if h : i < m then (pd ⟨i, h⟩).lam else A.zero

def ringSum (A : Alg) (f : ℕ → A.S) : ℕ → A.S
  | 0 => A.zero
  | R + 1 => A.add (ringSum A f R) (A.mul (f R) (f R))

theorem ev_ringSum (A : Alg) (f : ℕ → A.S) (R : ℕ) : A.ev (ringSum A f R) = ∑ r ∈ Finset.range R, A.ev (f r) ^ 2 := by
  induction R with
  | zero => simp [ringSum, A.ev_zero]
  | succ R ih => rw [ringSum, A.ev_add, A.ev_mul, ih, Finset.sum_range_succ]; ring

/-- the ring test: every scale equals the scale of the first piece of its ring (exact zero tests, no products) -/
def ringEqOK (A : Alg) {m : ℕ} (pd : Fin m → PDg A) (n : ℕ) (i : ℕ) : Bool :=
  A.isZero (A.sub (lamN A pd i) (lamN A pd ((i / n) * n)))

theorem ev_lamN_eq (A : Alg) {m : ℕ} (pd : Fin m → PDg A) (i : Fin m) : A.ev (lamN A pd i.val) = A.ev (pd i).lam := by
  unfold lamN; rw [dif_pos i.isLt]

theorem lam_ring (A : Alg) {m : ℕ} (pd : Fin m → PDg A) (n : ℕ) (i : ℕ) (h : ringEqOK A pd n i = true) :
    A.ev (lamN A pd i) = A.ev (lamN A pd ((i / n) * n)) := by
  have := A.isZero_sound _ h
  rw [A.ev_sub] at this
  linarith

/-- the sum of the squares of the scales, from the ring structure `m = n * R` -/
theorem sum_lam_sq_ring (A : Alg) {m : ℕ} (pd : Fin m → PDg A) (n R : ℕ) (hn : 0 < n) (hm : m = n * R)
    (h : ∀ i, i < m → ringEqOK A pd n i = true) :
    ∑ i, A.ev (pd i).lam ^ 2 = n * ∑ r ∈ Finset.range R, A.ev (lamN A pd (r * n)) ^ 2 := by
  have e1 : ∑ i : Fin m, A.ev (pd i).lam ^ 2 = ∑ i ∈ Finset.range m, A.ev (lamN A pd i) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => A.ev (lamN A pd i) ^ 2) m]
    exact Finset.sum_congr rfl (fun i _ => by rw [ev_lamN_eq])
  have e2 : ∑ i ∈ Finset.range m, A.ev (lamN A pd i) ^ 2 = ∑ i ∈ Finset.range m, A.ev (lamN A pd ((i / n) * n)) ^ 2 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [lam_ring A pd n i (h i (Finset.mem_range.mp hi))]
  have e3 := congrArg (fun k => ∑ i ∈ Finset.range k, A.ev (lamN A pd ((i / n) * n)) ^ 2) hm
  simp only at e3
  rw [e1, e2, e3]
  have := sum_ring (fun r => A.ev (lamN A pd (r * n)) ^ 2) n hn R
  simpa [mul_comm] using this

/-! ### the final theorem with real hypotheses for positivity and area -/

theorem thm2_of_cover_W3 (n : ℕ) (hn : 3 ≤ n) (C : Ctx A (2 * Real.pi / n)) (R8 : A.S) (hR : A.pos R8 = true) {m : ℕ}
    (pd : Fin m → PDg A) (W : Fin m → Fin 4 → A.S × A.S) (XY : Fin n → A.S × A.S)
    (hl : ∀ i, 0 < A.ev (pd i).lam) (hxy : xyOK C n XY = true) (hW : ∀ i, vtxOK C (pd i) (W i) = true)
    (hcont : ∀ i, containOneW A n R8 XY (W i) = true)
    (hsep : ∀ i j : Fin m, i < j → ∃ e, sepOKW A (W i) (W j) e = true)
    (harea : 16 * (A.ev C.sE ^ 2 * (2 * A.ev C.xE + A.ev C.tE) * ∑ i, A.ev (pd i).lam ^ 2) =
      n * (A.ev R8 ^ 2 * (2 - A.ev C.tE))) :
    Thm2Stmt n := by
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
  have harea' := harea
  rw [C.ev_t, C.ev_s] at harea'
  have hsum := sum_identity_ρ n hn C pd (A.ev R8 / 8) (by
    push_cast at harea'
    have e1 : ∑ i, A.ev (pd i).lam ^ 2 * (2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))
        = (∑ i, A.ev (pd i).lam ^ 2) * ((2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have : ∑ i, A.ev (pd i).lam ^ 2 * (2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))
        = n * A.ev R8 ^ 2 * (2 - 2 * Real.cos (2 * Real.pi / n)) / 16 := by
      rw [e1]
      linear_combination (1 / 16 : ℝ) * harea'
    rw [this]
    ring)
  intro ρ' hρ'
  have h0 := thm2_cover_abs n hn C (A.ev R8 / 8) hρ pd hl hsub hdisj hsum
  have hs : 0 < ρ' / (A.ev R8 / 8) := div_pos hρ' hρ
  have := SimTrapDec_smul h0 hs
  rw [regPoly_smul hs, div_mul_cancel₀ _ hρ.ne'] at this
  exact this

/-- the area identity from the ring test: `16 s² (2x+t) · n · Σ_r λ_{rn}² = n R8² (2 - t)` (exact zero test of `areaExprR`) -/
def areaExprR (A : Alg) {β : ℝ} (C : Ctx A β) (n R : ℕ) (R8 : A.S) (f : ℕ → A.S) : A.S :=
  A.sub (A.mul (A.ofInt 16) (A.mul (A.mul (A.mul C.sE C.sE) (A.add (A.mul (A.ofInt 2) C.xE) C.tE)) (A.mul (A.ofInt n) (ringSum A f R))))
    (A.mul (A.ofInt n) (A.mul (A.mul R8 R8) (A.sub (A.ofInt 2) C.tE)))

theorem areaR_of_ring (C : Ctx A α) (n R : ℕ) (hn : 0 < n) (R8 : A.S) {m : ℕ} (pd : Fin m → PDg A) (hm : m = n * R)
    (hring : ∀ i, i < m → ringEqOK A pd n i = true)
    (h : A.isZero (areaExprR A C n R R8 (fun r => lamN A pd (r * n))) = true) :
    16 * (A.ev C.sE ^ 2 * (2 * A.ev C.xE + A.ev C.tE) * ∑ i, A.ev (pd i).lam ^ 2) =
      n * (A.ev R8 ^ 2 * (2 - A.ev C.tE)) := by
  have h0 := A.isZero_sound _ h
  simp only [areaExprR, A.ev_sub, A.ev_mul, A.ev_add, A.ev_ofInt, ev_ringSum] at h0
  rw [sum_lam_sq_ring A pd n R hn hm hring]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  push_cast at h0
  linear_combination h0

def ringEqOKx (B : Alg) {m : ℕ} (pd : Fin m → PDg (fastAlg B)) (n i : ℕ) : Bool :=
  B.isZero ((fastAlg B).sub (lamN (fastAlg B) pd i) (lamN (fastAlg B) pd ((i / n) * n))).e

theorem ringEqOK_of_x {B : Alg} {m : ℕ} {pd : Fin m → PDg (fastAlg B)} {n i : ℕ} (h : ringEqOKx B pd n i = true) :
    ringEqOK (fastAlg B) pd n i = true := fast_isZero_of_exact h

end Erdos634.Draft.Wk73
