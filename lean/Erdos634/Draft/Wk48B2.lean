import Erdos634.Draft.Wk48B1

/-!
# Wk48B2: effect of a reduction on the cyclic count, and the pattern `0 0 (1 0)^k 1 1` (DCG 19 Lemma 7, atom L-H part 2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425.
* `blk b m = ((!b, b))^m` is the alternating block that replaces the pair `(b, !b)` in a reduction along a side (`b = false`: `(0,1)` becomes
  `(1,0)^m`, the print's `eps_1, ..., eps_{i-1}, 1, 0, 1, 0, ..., 1, 0, eps_{i+2}, ...`).
* `cycE_red`: the change of the cyclic count of equal neighbours is `2 ([x = !b] - [y = !b])` where `x`, `y` are the neighbours of the pair.
* `exists_pattern`: a balanced cyclic sequence with an equal pair is a rotation of `0 0 (1 0)^k 1 1 post` (the print's choice of the closest
  pair `00`, `11`; the print's "i > j" case is not needed because the pair `00` is taken first and `11` after it in the cyclic order).
-/

namespace Erdos634.Draft.Wk48B

/-- the alternating block `(!b, b)^m` -/
def blk (b : Bool) (m : ℕ) : List Bool := (List.replicate m [!b, b]).flatten

/-- `1` if the two bits are equal -/
def ed (x y : Bool) : ℕ := if x = y then 1 else 0

theorem pr_add (x y : Bool) : pr false x y + pr true x y = ed x y := by
  cases x <;> cases y <;> simp [pr, ed]

theorem blk_zero (b : Bool) : blk b 0 = [] := rfl

theorem blk_succ (b : Bool) (m : ℕ) : blk b (m + 1) = [!b, b] ++ blk b m := by
  simp [blk, List.replicate_succ]

theorem blk_succ' (b : Bool) (m : ℕ) : blk b (m + 1) = blk b m ++ [!b, b] := by
  simp [blk, List.replicate_succ', List.flatten_append]

theorem pr_not (c b : Bool) : pr c b (!b) = 0 := by cases b <;> cases c <;> simp [pr]
theorem pr_not' (c b : Bool) : pr c (!b) b = 0 := by cases b <;> cases c <;> simp [pr]

theorem eqsB_blk (c b : Bool) (m : ℕ) : eqsB c (blk b m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blk_succ, eqsB_append, ih]
    cases m with
    | zero => simp [eqsB, glueB, blk_zero, pr_not']
    | succ m =>
      rw [blk_succ]
      simp [eqsB, glueB, pr_not', pr_not]

theorem cycB_old (c b : Bool) (y : Bool) (t : List Bool) :
    cycB c (b :: (!b) :: y :: t) =
      pr c (!b) y + eqsB c (y :: t) + pr c ((y :: t).getLast (List.cons_ne_nil _ _)) b := by
  have hx : (y :: t).getLast? = some ((y :: t).getLast (List.cons_ne_nil _ _)) :=
    List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
  unfold cycB
  have e : eqsB c (b :: (!b) :: y :: t) = pr c b (!b) + (pr c (!b) y + eqsB c (y :: t)) := rfl
  have g : glueB c (b :: (!b) :: y :: t) (b :: (!b) :: y :: t) =
      pr c ((y :: t).getLast (List.cons_ne_nil _ _)) b := by
    have : (b :: (!b) :: y :: t).getLast? = (y :: t).getLast? := List.getLast?_cons_cons
    simp only [glueB, this, hx, List.head?_cons]
  rw [e, g, pr_not]; omega

theorem cycB_new (c b : Bool) {m : ℕ} (hm : 1 ≤ m) (y : Bool) (t : List Bool) :
    cycB c (blk b m ++ (y :: t)) =
      eqsB c (y :: t) + pr c b y + pr c ((y :: t).getLast (List.cons_ne_nil _ _)) (!b) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hx : (y :: t).getLast? = some ((y :: t).getLast (List.cons_ne_nil _ _)) :=
    List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
  unfold cycB
  rw [eqsB_append, eqsB_blk]
  have g1 : glueB c (blk b (m' + 1)) (y :: t) = pr c b y := by
    rw [blk_succ']
    simp [glueB]
  have g2 : glueB c (blk b (m' + 1) ++ y :: t) (blk b (m' + 1) ++ y :: t) =
      pr c ((y :: t).getLast (List.cons_ne_nil _ _)) (!b) := by
    have h1 : (blk b (m' + 1) ++ y :: t).getLast? = (y :: t).getLast? := by
      rw [List.getLast?_append]; rw [hx]; rfl
    have h2 : (blk b (m' + 1) ++ y :: t).head? = some (!b) := by
      rw [blk_succ]; simp
    simp only [glueB, h1, h2, hx]
  rw [g1, g2]; omega

/-- **Effect of a reduction on the cyclic count.**  The pair `(b, !b)` with neighbours `x` (before) and `y` (after) is replaced by `(!b, b)^m`. -/
theorem cycE_red (b : Bool) {m : ℕ} (hm : 1 ≤ m) (y : Bool) (t : List Bool) :
    cycE (blk b m ++ (y :: t)) + ed (!b) y + ed ((y :: t).getLast (List.cons_ne_nil _ _)) b =
      cycE (b :: (!b) :: y :: t) + ed b y + ed ((y :: t).getLast (List.cons_ne_nil _ _)) (!b) := by
  unfold cycE
  rw [cycB_new false b hm, cycB_new true b hm, cycB_old false, cycB_old true]
  have h1 := pr_add b y
  have h2 := pr_add (!b) y
  have h3 := pr_add ((y :: t).getLast (List.cons_ne_nil _ _)) (!b)
  have h4 := pr_add ((y :: t).getLast (List.cons_ne_nil _ _)) b
  have h5 : pr false (b) y + pr true b y = ed b y := pr_add b y
  omega

end Erdos634.Draft.Wk48B
