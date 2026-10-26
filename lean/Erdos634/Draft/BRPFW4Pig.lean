import Mathlib.Tactic
import Erdos634.Draft.BRPFW4Fan
import Erdos634.Draft.ThmDPig

/-!
Credit: M. Beeson and G. Rosu, 'Tiling a triangle into a prime number of congruent triangles' (arXiv 2607.23453 v3), Lemma 34 (pigeonhole of stopped ends).
# W4 S6: pigeonhole of stopped ends for the paper tile  (NOTE/UNAUDITED)
`pigB`: a nonempty chain of oriented edges (`ChB`: consecutive junctions carry a `FanB` fan, i.e. no two `gamma` meet) whose first edge does not start with `gamma` and whose last edge
does not end with `gamma` has a nonempty block of `c`-edges stopped at both ends (by `gamma` or by an end of the list).  Unlike the tile `gamma = 2 alpha`, two `beta` may meet in a fan, so
there is no `cm^j cp^i` shape: mixed orientations are allowed as printed.
-/
namespace Erdos634.Draft.BRPFW4
open Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmD

def CompatB (e e' : OE) : Prop := ∃ m : Cnt, FanB (Cnt.add (Cnt.add e.r.cnt e'.l.cnt) m)

def ChB : List OE → Prop
  | [] => True
  | [_] => True
  | e :: e' :: t => CompatB e e' ∧ ChB (e' :: t)

theorem compat_not_ggB {e e' : OE} (h : CompatB e e') : ¬ (e.r = .ga ∧ e'.l = .ga) := by
  rintro ⟨h1, h2⟩
  obtain ⟨⟨m1, m2, m3⟩, hf⟩ := h
  rw [h1, h2] at hf
  simp [FanB, Cnt.add, Ang.cnt] at hf
  omega

theorem isC_ends (e : OE) : isC e = true ↔ (e.l ≠ .ga ∧ e.r ≠ .ga) := by
  cases e <;> simp [isC, OE.l, OE.r]

theorem nonW_cases (e : OE) (h : e.l ≠ .ga) : isC e = true ∨ e.r = .ga := by
  cases e <;> simp_all [isC, OE.l, OE.r]

theorem pigB (l : List OE) (hne : l ≠ []) (hch : ChB l)
    (hh : ∀ e t, l = e :: t → e.l ≠ .ga) (hl : ∀ q e, l = q ++ [e] → e.r ≠ .ga) :
    ∃ pre run post : List OE, l = pre ++ run ++ post ∧ run ≠ [] ∧ (∀ e ∈ run, isC e = true) ∧
      (pre = [] ∨ ∃ q e, pre = q ++ [e] ∧ e.r = .ga) ∧ (post = [] ∨ ∃ e q, post = e :: q ∧ e.l = .ga) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons e t ih =>
    have hel : e.l ≠ .ga := hh e t rfl
    cases t with
    | nil =>
      have her : e.r ≠ .ga := hl [] e rfl
      have hc : isC e = true := (isC_ends e).2 ⟨hel, her⟩
      exact ⟨[], [e], [], by simp, by simp, by simpa using hc, Or.inl rfl, Or.inl rfl⟩
    | cons e' t' =>
      have hcomp : CompatB e e' := hch.1
      have hch' : ChB (e' :: t') := hch.2
      have hl' : ∀ q x, (e' :: t') = q ++ [x] → x.r ≠ .ga := by
        intro q x hx
        exact hl (e :: q) x (by rw [hx]; rfl)
      by_cases hCe : isC e = true
      · by_cases hw : e'.l = .ga
        · exact ⟨[], [e], e' :: t', by simp, by simp, by simpa using hCe, Or.inl rfl,
            Or.inr ⟨e', t', rfl, hw⟩⟩
        · have hh' : ∀ x y, (e' :: t') = x :: y → x.l ≠ .ga := by
            intro x y hxy
            have : x = e' := by injection hxy with h1; exact h1.symm
            subst this; exact hw
          obtain ⟨pre, run, post, hl2, hr, hrc, hpre, hpost⟩ := ih (List.cons_ne_nil _ _) hch' hh' hl'
          rcases hpre with hp | ⟨q, x, hq, hx⟩
          · subst hp
            refine ⟨[], e :: run, post, ?_, by simp, ?_, Or.inl rfl, hpost⟩
            · simp at hl2 ⊢; exact hl2
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact hCe
              · exact hrc y hy
          · refine ⟨e :: pre, run, post, ?_, hr, hrc, Or.inr ⟨e :: q, x, by rw [hq]; rfl, hx⟩, hpost⟩
            simp at hl2 ⊢; exact hl2
      · have her : e.r = .ga := (nonW_cases e hel).resolve_left hCe
        have hw : e'.l ≠ .ga := fun h => compat_not_ggB hcomp ⟨her, h⟩
        have hh' : ∀ x y, (e' :: t') = x :: y → x.l ≠ .ga := by
          intro x y hxy
          have : x = e' := by injection hxy with h1; exact h1.symm
          subst this; exact hw
        obtain ⟨pre, run, post, hl2, hr, hrc, hpre, hpost⟩ := ih (List.cons_ne_nil _ _) hch' hh' hl'
        rcases hpre with hp | ⟨q, x, hq, hx⟩
        · subst hp
          refine ⟨[e], run, post, ?_, hr, hrc, Or.inr ⟨[], e, rfl, her⟩, hpost⟩
          simp at hl2 ⊢; exact hl2
        · refine ⟨e :: pre, run, post, ?_, hr, hrc, Or.inr ⟨e :: q, x, by rw [hq]; rfl, hx⟩, hpost⟩
          simp at hl2 ⊢; exact hl2


end Erdos634.Draft.BRPFW4
