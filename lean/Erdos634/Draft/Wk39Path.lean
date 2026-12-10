import Erdos634.Draft.LaczFormalDCG19Ear48

/-!
# Wk39Path: path-replacement additivity of the winding number (the analytic core of polygon surgery)

NOTE / UNAUDITED.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, Discrete Comput. Geom. 19 (1998) 411-425
(the "reduction of A along a side" in the proof of Lemma 7 replaces the path `V_{i-1} V_i V_{i+1} V_{i+2}` of a polygon by a zig-zag
`V_{i-1} U_1 ... U_2 V_{i+2}`); Beeson-Zhang and the corpus ear/diagonal additivity (`windP_split`, `windP_ear`) for the winding layer.

What is proved (all in `ℂ`, the layer of `LaczFormal.WN.wind`; `windP` of the plane layer is `wind` after `toC`):
* `chainSum z a l`: the sum of the principal arguments `arg((b-z)/(a-z))` along the polyline `a, l_1, l_2, ...`.
* `chainSum_rev`: reversing a polyline off `z` negates it (iterated `arg_cancel`).
* `loop_replace`: for loops `u :: (p ++ w :: Y)` and `u :: (p' ++ w :: Y)` that differ only in the stretch between `u` and `w`,
  and `z` off the polyline `u, p', w`: `loopSum(P) - loopSum(P') = loopSum(Q)`, with `Q = u :: (p ++ w :: reverse p')` the closed polygon
  enclosed by the two stretches.  This is the general additivity of which the ear step (`windP_ear`) is the special case.
* `wind_replace`: the same for `wind` of `Fin`-indexed loops (bridge `wind_ofFn`).
* A negative control `arg_cancel_fails_on_segment`: the hypothesis `z` off the polyline cannot be dropped.
-/

open scoped Classical
open Erdos634.Draft.LaczFormal.WN (wind turnSum angStep)

namespace Erdos634.Draft.Wk39

/-- One step of the winding sum about `z`. -/
noncomputable def stepA (z a b : ℂ) : ℝ := Complex.arg ((b - z) / (a - z))

/-- The sum of the steps along the polyline `a, l_0, l_1, ...`. -/
noncomputable def chainSum (z : ℂ) : ℂ → List ℂ → ℝ
  | _, [] => 0
  | a, b :: t => stepA z a b + chainSum z b t

/-- Last point of the polyline `a, l`. -/
def lastOf : ℂ → List ℂ → ℂ
  | a, [] => a
  | _, b :: t => lastOf b t

/-- `z` avoids every segment of the polyline `a, l`. -/
def OffPath (z : ℂ) : ℂ → List ℂ → Prop
  | _, [] => True
  | a, b :: t => z ∉ segment ℝ a b ∧ OffPath z b t

/-- The winding sum (times `2π`) of the closed loop `u :: l`. -/
noncomputable def loopSum (z u : ℂ) (l : List ℂ) : ℝ := chainSum z u (l ++ [u])

theorem lastOf_append_singleton (a : ℂ) (l : List ℂ) (c : ℂ) : lastOf a (l ++ [c]) = c := by
  induction l generalizing a with
  | nil => rfl
  | cons b t ih => exact ih b

theorem chainSum_append (z a : ℂ) (l1 l2 : List ℂ) :
    chainSum z a (l1 ++ l2) = chainSum z a l1 + chainSum z (lastOf a l1) l2 := by
  induction l1 generalizing a with
  | nil => simp [chainSum, lastOf]
  | cons b t ih =>
    simp only [List.cons_append, chainSum, lastOf, ih b]
    ring

theorem chainSum_snoc (z a : ℂ) (l : List ℂ) (c : ℂ) :
    chainSum z a (l ++ [c]) = chainSum z a l + stepA z (lastOf a l) c := by
  rw [chainSum_append]
  simp [chainSum]

theorem stepA_antisymm {z a b : ℂ} (h : z ∉ segment ℝ a b) : stepA z a b + stepA z b a = 0 := by
  unfold stepA
  exact Erdos634.Draft.LaczFormal4E.arg_cancel a b z h

/-- Reversing a polyline that avoids `z` negates its winding sum. -/
theorem chainSum_rev (z : ℂ) (l : List ℂ) : ∀ (a b : ℂ), OffPath z a (l ++ [b]) →
    chainSum z a (l ++ [b]) + chainSum z b (l.reverse ++ [a]) = 0 := by
  induction l with
  | nil =>
    intro a b h
    have h1 : z ∉ segment ℝ a b := h.1
    simpa [chainSum] using stepA_antisymm h1
  | cons c t ih =>
    intro a b h
    have h1 : z ∉ segment ℝ a c := h.1
    have h2 : OffPath z c (t ++ [b]) := h.2
    have ih' := ih c b h2
    have e : (c :: t).reverse ++ [a] = (t.reverse ++ [c]) ++ [a] := by simp
    rw [e, chainSum_snoc z b (t.reverse ++ [c]) a, lastOf_append_singleton]
    simp only [List.cons_append, chainSum]
    have := stepA_antisymm h1
    linarith

/-- **Path replacement.**  Loops `u :: (p ++ w :: Y)` and `u :: (p' ++ w :: Y)` differ only in the stretch `u -> p -> w` versus
`u -> p' -> w`.  If `z` avoids the polyline `u, p', w`, the difference of the winding sums is the winding sum of the closed polygon
`Q = u :: (p ++ w :: reverse p')` bounded by the two stretches. -/
theorem loop_replace (z u w : ℂ) (p p' Y : List ℂ) (h : OffPath z u (p' ++ [w])) :
    loopSum z u (p ++ w :: Y) - loopSum z u (p' ++ w :: Y) = loopSum z u (p ++ w :: p'.reverse) := by
  have e1 : ∀ q : List ℂ, loopSum z u (q ++ w :: Y) = chainSum z u (q ++ [w]) + chainSum z w (Y ++ [u]) := by
    intro q
    unfold loopSum
    have : (q ++ w :: Y) ++ [u] = (q ++ [w]) ++ (Y ++ [u]) := by simp
    rw [this, chainSum_append, lastOf_append_singleton]
  have e2 : loopSum z u (p ++ w :: p'.reverse) = chainSum z u (p ++ [w]) + chainSum z w (p'.reverse ++ [u]) := by
    unfold loopSum
    have : (p ++ w :: p'.reverse) ++ [u] = (p ++ [w]) ++ (p'.reverse ++ [u]) := by simp
    rw [this, chainSum_append, lastOf_append_singleton]
  have e3 := chainSum_rev z p' u w h
  rw [e1, e1, e2]
  linarith

theorem lastOf_ofFn (z : ℂ) : ∀ (k : ℕ) (g : Fin (k + 1) → ℂ),
    lastOf (g 0) (List.ofFn (fun j : Fin k => g j.succ)) = g (Fin.last k) := by
  intro k
  induction k with
  | zero => intro g; simp [lastOf]
  | succ k ih =>
    intro g
    rw [List.ofFn_succ]
    show lastOf (g (Fin.succ 0)) (List.ofFn (fun j : Fin k => g (Fin.succ (Fin.succ j)))) = g (Fin.last (k + 1))
    have := ih (fun j => g j.succ)
    simpa [Fin.succ_last] using this

theorem chainSum_ofFn (z : ℂ) : ∀ (k : ℕ) (g : Fin (k + 1) → ℂ),
    chainSum z (g 0) (List.ofFn (fun j : Fin k => g j.succ)) = ∑ i : Fin k, stepA z (g i.castSucc) (g i.succ) := by
  intro k
  induction k with
  | zero => intro g; simp [chainSum]
  | succ k ih =>
    intro g
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    show stepA z (g 0) (g (Fin.succ 0)) + chainSum z (g (Fin.succ 0)) (List.ofFn (fun j : Fin k => g (Fin.succ (Fin.succ j)))) = _
    have := ih (fun j => g j.succ)
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_castSucc] at this ⊢
    rw [this]

theorem turnSum_ofFn (z : ℂ) (k : ℕ) (g : Fin (k + 1) → ℂ) :
    turnSum g z = loopSum z (g 0) (List.ofFn (fun j : Fin k => g j.succ)) := by
  unfold loopSum
  rw [chainSum_snoc, lastOf_ofFn z k g, chainSum_ofFn z k g]
  unfold turnSum angStep
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.coeSucc_eq_succ]; rfl
  · rw [Fin.last_add_one]; rfl

/-- Winding number of a `Fin`-indexed loop in terms of lists. -/
theorem wind_ofFn {n : ℕ} [NeZero n] (f : Fin n → ℂ) (z u : ℂ) (l : List ℂ) (hl : List.ofFn f = u :: l) :
    wind f z = loopSum z u l / (2 * Real.pi) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  rw [List.ofFn_succ] at hl
  obtain ⟨h0, h1⟩ := List.cons.inj hl
  unfold wind
  rw [turnSum_ofFn z k f, h0, h1]

/-- **Winding-number surgery for `Fin`-indexed loops.**  If `f`, `f'`, `q` are loops with vertex lists
`u :: (p ++ w :: Y)`, `u :: (p' ++ w :: Y)`, `u :: (p ++ w :: reverse p')` and `z` avoids the polyline `u, p', w`, then
`wind f z = wind f' z + wind q z`. -/
theorem wind_replace {n n' r : ℕ} [NeZero n] [NeZero n'] [NeZero r] (f : Fin n → ℂ) (f' : Fin n' → ℂ) (q : Fin r → ℂ)
    (z u w : ℂ) (p p' Y : List ℂ) (hf : List.ofFn f = u :: (p ++ w :: Y)) (hf' : List.ofFn f' = u :: (p' ++ w :: Y))
    (hq : List.ofFn q = u :: (p ++ w :: p'.reverse)) (h : OffPath z u (p' ++ [w])) :
    wind f z = wind f' z + wind q z := by
  rw [wind_ofFn f z u _ hf, wind_ofFn f' z u _ hf', wind_ofFn q z u _ hq]
  have := loop_replace z u w p p' Y h
  rw [← add_div]
  congr 1
  linarith

/-! ### Negative control: the hypothesis "`z` off the polyline" cannot be dropped -/

theorem arg_cancel_fails_on_segment : stepA 0 (-1) 1 + stepA 0 1 (-1) ≠ 0 := by
  unfold stepA
  have h1 : ((1 : ℂ) - 0) / (-1 - 0) = -1 := by norm_num
  have h2 : ((-1 : ℂ) - 0) / (1 - 0) = -1 := by norm_num
  rw [h1, h2, Complex.arg_neg_one]
  have := Real.pi_pos
  intro h; linarith

/-- Positive witness: the triangle `0, 1, i` replaced by `0, 1, i` via a two-vertex stretch is trivially consistent
(`p = p'` gives `wind q = 0`, i.e. the loop sums cancel). -/
theorem loop_replace_self (z u w : ℂ) (p Y : List ℂ) (h : OffPath z u (p ++ [w])) :
    loopSum z u (p ++ w :: p.reverse) = 0 := by
  have := loop_replace z u w p p Y h
  linarith

end Erdos634.Draft.Wk39
