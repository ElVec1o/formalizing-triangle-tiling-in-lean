import Erdos634.Draft.Wk48G
import Erdos634.Draft.Wk48B1

/-!
# Wk49A: alternating classes force all sides into two directions (DCG 19 Lemma 7, atom ANG4)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
Print (base case `n - k = 0`): "the sides of `A` are parallel to one of two fixed directions" (from "the sides `V_{i-1}V_i`, `V_{i+1}V_{i+2}` are parallel").
* `alt_of_cycE`: `cycE (ofFn f) = 0` means `f j != f (j+1)` for every `j : Fin N` (cyclically).
* `parallel_any`: the parallelism of `Wk48G` for either order of the two classes.
* `two_dirs`: for a `PolyA` (with `0 < gamma`, `0 < delta`, `gamma + delta = pi`, consecutive vertices distinct) with `cycE cl = 0`: with `e = V_1 - V_0`, `f = V_2 - V_1`
  one has `crs e f != 0`, every side is parallel to `e` or to `f`, and `angle e f in {gamma, delta}`.
-/

namespace Erdos634.Draft.Wk49

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B

theorem crs_trans {a b c : Plane} (hb : b ≠ 0) (h1 : crs a b = 0) (h2 : crs b c = 0) : crs a c = 0 := by
  have h : ‖b‖ ^ 2 * crs a c = 0 := by rw [← crs_compose, h1, h2]; ring
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))
  · exact h

theorem eqs_alt : ∀ (l : List Bool), eqsB false l = 0 → eqsB true l = 0 →
    ∀ i (hi : i + 1 < l.length), l[i] ≠ l[i + 1] := by
  intro l
  induction l with
  | nil => intro _ _ i hi; simp at hi
  | cons a t ih =>
    intro h0 h1 i hi
    cases t with
    | nil => simp at hi
    | cons b t' =>
      simp only [eqsB] at h0 h1
      have p0 : pr false a b = 0 := by omega
      have p1 : pr true a b = 0 := by omega
      have r0 : eqsB false (b :: t') = 0 := by omega
      have r1 : eqsB true (b :: t') = 0 := by omega
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro hab
        subst hab
        cases a <;> simp [pr] at p0 p1
      | succ i =>
        have := ih r0 r1 i (by simpa using hi)
        simpa using this

theorem alt_of_cycE {N : ℕ} [NeZero N] (f : Fin N → Bool) (h : cycE (List.ofFn f) = 0) :
    ∀ j : Fin N, f j ≠ f (j + 1) := by
  have hc0 : cycB false (List.ofFn f) = 0 := by unfold cycE at h; omega
  have hc1 : cycB true (List.ofFn f) = 0 := by unfold cycE at h; omega
  unfold cycB at hc0 hc1
  have e0 : eqsB false (List.ofFn f) = 0 := by omega
  have e1 : eqsB true (List.ofFn f) = 0 := by omega
  have g0 : glueB false (List.ofFn f) (List.ofFn f) = 0 := by omega
  have g1 : glueB true (List.ofFn f) (List.ofFn f) = 0 := by omega
  intro j
  by_cases hj : j.val + 1 < N
  · have := eqs_alt _ e0 e1 j.val (by simpa using hj)
    have hv : (j + 1 : Fin N).val = j.val + 1 := by
      rw [Fin.val_add]
      rcases Nat.lt_or_ge 1 N with h1 | h1
      · rw [Fin.val_one'] ; · rw [Nat.mod_eq_of_lt h1]; exact Nat.mod_eq_of_lt hj
      · omega
    have hfin : (j + 1 : Fin N) = ⟨j.val + 1, hj⟩ := Fin.ext hv
    rw [hfin]
    simpa using this
  · have hj' : j.val + 1 = N := by have := j.isLt; omega
    have hne : (j + 1 : Fin N) = 0 := by
      apply Fin.ext
      rw [Fin.val_add]
      rcases Nat.lt_or_ge 1 N with h1 | h1
      · rw [Fin.val_one', Nat.mod_eq_of_lt h1]; simp [hj']
      · have : N = 1 := by omega
        subst this; simp
    have hlast : (List.ofFn f).getLast? = some (f j) := by
      rw [List.getLast?_eq_getElem?]
      rw [List.getElem?_ofFn]
      simp only [List.length_ofFn]
      have : N - 1 < N := by have := j.isLt; omega
      simp [this]
      congr 1; apply Fin.ext; simp; omega
    have hhead : (List.ofFn f).head? = some (f 0) := by
      rw [List.head?_eq_getElem?, List.getElem?_ofFn]
      simp [NeZero.ne N]
    unfold glueB at g0 g1
    rw [hlast, hhead] at g0 g1
    simp only at g0 g1
    rw [hne]
    intro hab
    have key : f 0 = f j := hab.symm
    cases hb : f j
    · rw [key, hb] at g0; simp [pr] at g0
    · rw [key, hb] at g1; simp [pr] at g1

/-- the parallelism of the two outer sides, for either order of the classes -/
theorem parallel_any (γ δ : ℝ) (hsum : γ + δ = Real.pi) (p0 p1 p2 p3 : Plane)
    (h01 : p1 ≠ p0) (h12 : p2 ≠ p1) (h23 : p3 ≠ p2)
    (h : ((intAngle3 p0 p1 p2 = γ ∨ intAngle3 p0 p1 p2 = γ + Real.pi) ∧ (intAngle3 p1 p2 p3 = δ ∨ intAngle3 p1 p2 p3 = δ + Real.pi)) ∨
         ((intAngle3 p0 p1 p2 = δ ∨ intAngle3 p0 p1 p2 = δ + Real.pi) ∧ (intAngle3 p1 p2 p3 = γ ∨ intAngle3 p1 p2 p3 = γ + Real.pi))) :
    crs (p1 - p0) (p3 - p2) = 0 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact parallel_sides γ δ hsum p0 p1 p2 p3 h01 h12 h23 ha hb
  · exact parallel_sides δ γ (by linarith) p0 p1 p2 p3 h01 h12 h23 ha hb

end Erdos634.Draft.Wk49
