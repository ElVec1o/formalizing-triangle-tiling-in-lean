import Erdos634.Draft.Wk48B3

/-!
# Wk48C: the induction skeleton of DCG 19 Lemma 7 (atom L-H, closed)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`lemma7_skeleton` is the printed induction on `n - k` (the number of adjacent `00` pairs of the 0-1 sequence) with the geometry abstracted into
two hypotheses:
* `red` (one reduction along a side `V_i V_{i+1}` with `(eps_i, eps_{i+1}) = (0, 1)`): for every polygon `A` whose cyclic 0-1 sequence is a rotation of
  `0 1 y t`, there are `m >= 1` and a polygon `A'` whose sequence is a rotation of `(1 0)^m y t`, and `Good A' -> Good A` (a decomposition of the
  reduced polygon plus the `m` trapezoids is a decomposition of `A`).  [`m` is supplied by the geometry; the combinatorics holds for every `m >= 1`.]
* `base` (the case `n - k = 0`, alternating sequence: two directions, parallelograms, Lemma 6).
Conclusion: every polygon with balanced sequence is `Good`.  Both hypotheses are consumed with the exact index conventions of the print; the
print's second reduction direction `(1, 0)` and the case `i > j` are not needed (the closest pair is taken as `00` first, then `11`, cyclically).
-/

namespace Erdos634.Draft.Wk48B

theorem count_blk (b : Bool) (m : ℕ) : (blk b m).count true = m ∧ (blk b m).count false = m := by
  induction m with
  | zero => simp [blk_zero]
  | succ m ih =>
    rw [blk_succ]
    cases b <;> simp [List.count_append, ih.1, ih.2] <;> omega

theorem bal_red {m : ℕ} {c0 : List Bool} (h : bal (false :: true :: c0)) : bal (blk false m ++ c0) := by
  have := count_blk false m
  unfold bal at *
  simp [List.count_append, this.1, this.2] at *
  omega

theorem lemma7_skeleton {X : Type*} (cl : X → List Bool) (Good : X → Prop)
    (red : ∀ A y t, (cl A).IsRotated (false :: true :: y :: t) →
      ∃ m, 1 ≤ m ∧ ∃ A', (cl A').IsRotated (blk false m ++ (y :: t)) ∧ (Good A' → Good A))
    (base : ∀ A, bal (cl A) → cycE (cl A) = 0 → Good A) :
    ∀ A, bal (cl A) → Good A := by
  suffices H : ∀ E, ∀ A, bal (cl A) → cycE (cl A) = E → Good A by
    intro A hA; exact H _ A hA rfl
  intro E
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    intro A hb hE
    by_cases h0 : E = 0
    · exact base A hb (by rw [hE, h0])
    have hpos : 0 < cycE (cl A) := by omega
    -- the pattern, then induction on `k`
    have inner : ∀ k, ∀ A, bal (cl A) → cycE (cl A) = E → ∀ post, (cl A).IsRotated (pat k post) → Good A := by
      intro k
      induction k with
      | zero =>
        intro A hb hE post hrot
        have e1 : pat 0 post = [false] ++ (false :: true :: true :: post) := by simp [pat, blk_zero]
        have h1 := List.isRotated_append (l := [false]) (l' := false :: true :: true :: post)
        rw [← e1] at h1
        have h2 : (cl A).IsRotated (false :: true :: true :: (post ++ [false])) := by
          refine hrot.trans (h1.trans ?_)
          simp only [List.cons_append, List.append_nil, List.nil_append]
          exact List.IsRotated.refl _
        obtain ⟨m, hm, A', hA', hG⟩ := red A true (post ++ [false]) h2
        have hbA : bal (cl A) := hb
        have hb0 : bal (false :: true :: true :: (post ++ [false])) := bal_rot h2 hbA
        have hb1 : bal (blk false m ++ (true :: (post ++ [false]))) := bal_red (c0 := true :: (post ++ [false])) hb0
        have hbA' : bal (cl A') := bal_rot hA'.symm hb1
        have hred := cycE_red false hm true (post ++ [false])
        have hx : ((true :: (post ++ [false])).getLast (List.cons_ne_nil _ _)) = false := by simp
        rw [hx] at hred
        simp only [Bool.not_false, ed] at hred
        have hEold : cycE (false :: true :: true :: (post ++ [false])) = E := by rw [← cycE_rot h2]; exact hE
        have hEnew : cycE (cl A') < E := by
          rw [cycE_rot hA']; simp at hred; omega
        exact hG (ih _ hEnew A' hbA' rfl)
      | succ k ihk =>
        intro A hb hE post hrot
        set Xl : List Bool := [false, false] ++ blk false k ++ [true] with hXl
        have e1 : pat (k + 1) post = Xl ++ (false :: true :: true :: post) := by
          simp [pat, blk_succ', hXl, List.append_assoc]
        have h1 := List.isRotated_append (l := Xl) (l' := false :: true :: true :: post)
        rw [← e1] at h1
        have h2 : (cl A).IsRotated (false :: true :: true :: (post ++ Xl)) := by
          refine hrot.trans (h1.trans ?_)
          simp only [List.cons_append]
          exact List.IsRotated.refl _
        obtain ⟨m, hm, A', hA', hG⟩ := red A true (post ++ Xl) h2
        have hb0 : bal (false :: true :: true :: (post ++ Xl)) := bal_rot h2 hb
        have hb1 : bal (blk false m ++ (true :: (post ++ Xl))) := bal_red (c0 := true :: (post ++ Xl)) hb0
        have hbA' : bal (cl A') := bal_rot hA'.symm hb1
        have hred := cycE_red false hm true (post ++ Xl)
        have hx : ((true :: (post ++ Xl)).getLast (List.cons_ne_nil _ _)) = true := by simp [hXl]
        rw [hx] at hred
        simp only [Bool.not_false, ed] at hred
        have hEold : cycE (false :: true :: true :: (post ++ Xl)) = E := by rw [← cycE_rot h2]; exact hE
        have hEnew : cycE (cl A') = E := by
          rw [cycE_rot hA']; simp at hred; omega
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine hG (ihk A' hbA' hEnew (false :: (blk false m' ++ ([true] ++ post))) ?_)
        have h3 := List.isRotated_append (l := blk false (m' + 1) ++ (true :: post)) (l' := Xl)
        refine hA'.trans ?_
        have e2 : blk false (m' + 1) ++ (true :: (post ++ Xl)) = (blk false (m' + 1) ++ (true :: post)) ++ Xl := by
          simp
        have e3 : Xl ++ (blk false (m' + 1) ++ (true :: post)) =
            pat k (false :: (blk false m' ++ ([true] ++ post))) := by
          simp [pat, blk_succ, hXl, List.append_assoc]
        rw [e2]
        exact h3.trans (by rw [e3])
    obtain ⟨k, post, hrot⟩ := exists_pattern hb hpos
    exact inner k A hb hE post hrot

end Erdos634.Draft.Wk48B
