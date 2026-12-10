import Mathlib

/-!
# Wk48B1: cyclic equal-neighbour counts of a 0-1 sequence (DCG 19 Lemma 7, atom L-H part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425
(the 0-1 sequence of Lemma 7 and the quantity `n - k`).
For a cyclic 0-1 sequence `l` (a `List Bool`, `false = 0`, `true = 1`), `cycB c l` counts the cyclic adjacent pairs `(c, c)`; for a
balanced sequence (as many 0 as 1; this is `n` each in Lemma 7) the number of cyclic `00` pairs equals the number of cyclic `11` pairs, and
both equal `n - k` of the print.  `cycE = cycB false + cycB true` is the measure; it is invariant under rotation (relabelling the vertices).
-/

namespace Erdos634.Draft.Wk48B

/-- `1` if both entries are `c`. -/
def pr (c x y : Bool) : ℕ := if x = c ∧ y = c then 1 else 0

/-- linear count of adjacent `(c, c)` pairs -/
def eqsB (c : Bool) : List Bool → ℕ
  | a :: b :: t => pr c a b + eqsB c (b :: t)
  | _ => 0

/-- the pair formed by the last entry of `u` and the first entry of `v` -/
def glueB (c : Bool) (u v : List Bool) : ℕ :=
  match u.getLast?, v.head? with
  | some x, some y => pr c x y
  | _, _ => 0

/-- cyclic count of `(c, c)` pairs -/
def cycB (c : Bool) (l : List Bool) : ℕ := eqsB c l + glueB c l l

/-- the cyclic count of equal neighbours, `= 2 (n - k)` for a balanced sequence -/
def cycE (l : List Bool) : ℕ := cycB false l + cycB true l

/-- balanced: as many `true` as `false` -/
def bal (l : List Bool) : Prop := l.count true = l.count false

theorem eqsB_append (c : Bool) (u v : List Bool) : eqsB c (u ++ v) = eqsB c u + eqsB c v + glueB c u v := by
  induction u with
  | nil => simp [eqsB, glueB]
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [eqsB, glueB]
      | cons d v' => simp [eqsB, glueB, add_comm]
    | cons b u' =>
      have h := ih
      simp only [List.cons_append] at h ⊢
      simp only [eqsB, glueB, List.getLast?_cons_cons] at h ⊢
      rw [h]; omega

theorem glueB_self_append (c : Bool) {u v : List Bool} (hu : u ≠ []) (hv : v ≠ []) :
    glueB c (u ++ v) (u ++ v) = glueB c v u := by
  have h1 : (u ++ v).getLast? = v.getLast? := by
    rw [List.getLast?_append]
    obtain ⟨d, hd⟩ : ∃ d, v.getLast? = some d := ⟨_, List.getLast?_eq_some_getLast hv⟩
    rw [hd]; rfl
  have h2 : (u ++ v).head? = u.head? := by
    obtain ⟨b, u', rfl⟩ := List.exists_cons_of_ne_nil hu
    rfl
  unfold glueB
  rw [h1, h2]

theorem cycB_comm (c : Bool) (u v : List Bool) : cycB c (u ++ v) = cycB c (v ++ u) := by
  by_cases hu : u = []
  · simp [hu]
  by_cases hv : v = []
  · simp [hv]
  unfold cycB
  rw [eqsB_append, eqsB_append, glueB_self_append c hu hv, glueB_self_append c hv hu]
  omega

theorem cycB_rot (c : Bool) {l l' : List Bool} (h : l.IsRotated l') : cycB c l = cycB c l' := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l]
  exact cycB_comm c _ _

theorem cycE_rot {l l' : List Bool} (h : l.IsRotated l') : cycE l = cycE l' := by
  unfold cycE; rw [cycB_rot false h, cycB_rot true h]

theorem bal_rot {l l' : List Bool} (h : l.IsRotated l') (hb : bal l) : bal l' := by
  unfold bal at *
  rw [← h.perm.count_eq, ← h.perm.count_eq]; exact hb

/-! ### Balance identity: for a balanced cyclic sequence `#00 = #11` -/

/-- indicator of `false` as an integer -/
def fi (b : Bool) : ℤ := if b = false then 1 else 0

theorem pr_diff (x y : Bool) : (pr false x y : ℤ) - pr true x y = fi x + fi y - 1 := by
  cases x <;> cases y <;> simp [pr, fi]

theorem eqsB_diff (a : Bool) (t : List Bool) :
    (eqsB false (a :: t) : ℤ) - eqsB true (a :: t) =
      2 * ((a :: t).count false : ℤ) - fi a - fi ((a :: t).getLast (List.cons_ne_nil _ _)) - (t.length : ℤ) := by
  induction t generalizing a with
  | nil => cases a <;> simp [eqsB, fi]
  | cons b t ih =>
    have h := ih b
    have e1 : eqsB false (a :: b :: t) = pr false a b + eqsB false (b :: t) := rfl
    have e2 : eqsB true (a :: b :: t) = pr true a b + eqsB true (b :: t) := rfl
    have hl : ((a :: b :: t).getLast (List.cons_ne_nil _ _)) = ((b :: t).getLast (List.cons_ne_nil _ _)) := by
      exact List.getLast_cons_cons
    have hp := pr_diff a b
    rw [e1, e2, hl]
    push_cast
    have hc : ((a :: b :: t).count false : ℤ) = (if a = false then 1 else 0) + ((b :: t).count false : ℤ) := by
      rw [List.count_cons]; simp; omega
    have hfa : fi a = if a = false then 1 else 0 := rfl
    have hlen : ((b :: t).length : ℤ) = t.length + 1 := by simp
    rw [hc]
    simp only [List.length_cons] at h ⊢
    push_cast at h ⊢
    linarith

theorem glueB_self_diff (a : Bool) (t : List Bool) :
    (glueB false (a :: t) (a :: t) : ℤ) - glueB true (a :: t) (a :: t) =
      fi ((a :: t).getLast (List.cons_ne_nil _ _)) + fi a - 1 := by
  have : (a :: t).getLast? = some ((a :: t).getLast (List.cons_ne_nil _ _)) := List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
  simp only [glueB, this, List.head?_cons]
  exact pr_diff _ _

theorem cycB_balance {l : List Bool} (hb : bal l) : cycB false l = cycB true l := by
  rcases l with _ | ⟨a, t⟩
  · simp [cycB, eqsB, glueB]
  · have h1 := eqsB_diff a t
    have h2 := glueB_self_diff a t
    have h3 := List.count_true_add_count_false (a :: t)
    unfold bal at hb
    have : ((a :: t).count false : ℤ) = (a :: t).count true := by exact_mod_cast hb.symm
    have h4 : (((a :: t).count true + (a :: t).count false : ℕ) : ℤ) = ((a :: t).length : ℤ) := by exact_mod_cast h3
    simp only [List.length_cons] at h4
    push_cast at h4
    have : (cycB false (a :: t) : ℤ) = cycB true (a :: t) := by
      unfold cycB; push_cast; linarith
    exact_mod_cast this

end Erdos634.Draft.Wk48B
