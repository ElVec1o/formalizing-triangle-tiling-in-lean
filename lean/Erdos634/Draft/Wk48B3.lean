import Erdos634.Draft.Wk48B2

/-!
# Wk48B3: existence of the pattern `0 0 (1 0)^k 1 1` in a balanced cyclic sequence with an equal pair (DCG 19 Lemma 7, atom L-H part 3)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425.
This is the print's "let the indices `i`, `j` be such that `eps_i = eps_{i+1} = 0`, `eps_j = eps_{j+1} = 1`, `|i - j|` minimal": the sequence between the
two pairs alternates, `0, 0, 1, 0, 1, 0, ..., 1, 0, 1, 1`.
-/

namespace Erdos634.Draft.Wk48B

/-- the pattern, with `post` the rest of the cycle -/
def pat (k : ℕ) (post : List Bool) : List Bool := [false, false] ++ blk false k ++ [true, true] ++ post

theorem eqsB_pair {c : Bool} {l : List Bool} (h : 0 < eqsB c l) : ∃ u v, l = u ++ [c, c] ++ v := by
  induction l with
  | nil => simp [eqsB] at h
  | cons a l ih =>
    cases l with
    | nil => simp [eqsB] at h
    | cons b l =>
      by_cases hp : pr c a b = 1
      · have hab : a = c ∧ b = c := by
          by_contra hn; simp [pr, hn] at hp
        obtain ⟨rfl, rfl⟩ := hab
        exact ⟨[], l, rfl⟩
      · have h' : 0 < eqsB c (b :: l) := by
          have : pr c a b = 0 := by
            unfold pr at *; split_ifs at * <;> simp_all
          simp only [eqsB, this] at h; omega
        obtain ⟨u, v, e⟩ := ih h'
        exact ⟨a :: u, v, by rw [e]; rfl⟩

/-- a cyclic `(c, c)` pair, rotated to the front -/
theorem cyc_pair {c : Bool} {l : List Bool} (hl : 2 ≤ l.length) (h : 0 < cycB c l) :
    ∃ r, l.IsRotated ([c, c] ++ r) := by
  unfold cycB at h
  by_cases h1 : 0 < eqsB c l
  · obtain ⟨u, v, e⟩ := eqsB_pair h1
    refine ⟨v ++ u, ?_⟩
    rw [e, List.append_assoc]
    have := List.isRotated_append (l := u) (l' := [c, c] ++ v)
    simpa [List.append_assoc] using this
  · have h2 : 0 < glueB c l l := by omega
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by rintro rfl; simp at hl)
    rcases List.eq_nil_or_concat w with rfl | ⟨w', d, rfl⟩
    · simp at hl
    · have hlast : (a :: (w' ++ [d])).getLast? = some d := by
        rw [← List.cons_append, List.getLast?_append]; simp
      simp only [glueB, List.concat_eq_append, hlast, List.head?_cons] at h2
      have hd : d = c ∧ a = c := by
        by_contra hn; simp [pr, hn] at h2
      obtain ⟨hd1, hd2⟩ := hd
      have hd2' : a = d := hd2.trans hd1.symm
      rw [← hd1, hd2']
      refine ⟨w', ?_⟩
      have r1 : (d :: (w' ++ [d])).IsRotated ((w' ++ [d]) ++ [d]) := by
        have := List.isRotated_append (l := [d]) (l' := w' ++ [d])
        simpa using this
      have r2 : ((w' ++ [d]) ++ [d]).IsRotated ([d, d] ++ w') := by
        have := List.isRotated_append (l := w') (l' := [d, d])
        simpa [List.append_assoc] using this
      simpa only [List.concat_eq_append] using r1.trans r2

/-- the search for the closest `11` after a `00`, with the alternating block `(1 0)^j` already scanned -/
theorem lin : ∀ (n : ℕ) (w1 : List Bool), w1.length = n → ∀ (j : ℕ) (a w2 : List Bool),
    ∃ pre k post, a ++ [false, false] ++ blk false j ++ w1 ++ [true, true] ++ w2 =
      pre ++ [false, false] ++ blk false k ++ [true, true] ++ post := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w1 hlen j a w2
    cases w1 with
    | nil => exact ⟨a, j, w2, by simp⟩
    | cons d w1' =>
      cases d with
      | false =>
        cases j with
        | zero =>
          obtain ⟨pre, k, post, e⟩ := ih w1'.length (by simp at hlen; omega) w1' rfl 0 (a ++ [false]) w2
          exact ⟨pre, k, post, by simpa [blk_zero] using e⟩
        | succ j =>
          obtain ⟨pre, k, post, e⟩ := ih w1'.length (by simp at hlen; omega) w1' rfl 0
            (a ++ [false, false] ++ blk false j ++ [true]) w2
          refine ⟨pre, k, post, ?_⟩
          rw [← e]; simp [blk_succ', blk_zero]
      | true =>
        cases w1' with
        | nil => exact ⟨a, j, [true] ++ w2, by simp⟩
        | cons e w1'' =>
          cases e with
          | true => exact ⟨a, j, w1'' ++ [true, true] ++ w2, by simp⟩
          | false =>
            obtain ⟨pre, k, post, e⟩ := ih w1''.length (by simp at hlen; omega) w1'' rfl (j + 1) a w2
            refine ⟨pre, k, post, ?_⟩
            rw [← e]; simp [blk_succ']

/-- **Pattern existence.**  A balanced cyclic 0-1 sequence with an equal neighbour pair is a rotation of `0 0 (1 0)^k 1 1 post`. -/
theorem exists_pattern {l : List Bool} (hb : bal l) (hE : 0 < cycE l) :
    ∃ k post, l.IsRotated (pat k post) := by
  have hbal := cycB_balance hb
  have hF : 0 < cycB false l := by unfold cycE at hE; omega
  have hT : 0 < cycB true l := by rw [← hbal]; exact hF
  have hlen : 2 ≤ l.length := by
    by_contra hn
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [cycB, eqsB, glueB] at hF
    · cases a <;> simp [bal] at hb
    · simp at hn
  obtain ⟨r, hr⟩ := cyc_pair hlen hF
  have hTr : 0 < cycB true ([false, false] ++ r) := by rw [← cycB_rot true hr]; exact hT
  have h2 : 0 < eqsB true r := by
    unfold cycB at hTr
    cases r with
    | nil => simp [eqsB, glueB, pr] at hTr
    | cons x r' =>
      have e1 : eqsB true ([false, false] ++ x :: r') = eqsB true (x :: r') := by
        simp [eqsB, pr]
      have e2 : glueB true ([false, false] ++ x :: r') ([false, false] ++ x :: r') = 0 := by
        have : ([false, false] ++ x :: r').getLast? = (x :: r').getLast? := by simp
        obtain ⟨z, hz⟩ : ∃ z, (x :: r').getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
        simp [glueB, hz, pr]
      rw [e1, e2] at hTr; omega
  obtain ⟨a, v, e⟩ := eqsB_pair h2
  obtain ⟨pre, k, post, e'⟩ := lin a.length a rfl 0 [] v
  refine ⟨k, post ++ pre, ?_⟩
  have key : [false, false] ++ r = pre ++ ([false, false] ++ blk false k ++ [true, true] ++ post) := by
    rw [e]; simpa [blk_zero, List.append_assoc] using e'
  have h3 := List.isRotated_append (l := pre) (l' := [false, false] ++ blk false k ++ [true, true] ++ post)
  rw [← key] at h3
  refine hr.trans (h3.trans ?_)
  simp [pat, List.append_assoc]
  exact List.IsRotated.refl _

end Erdos634.Draft.Wk48B
