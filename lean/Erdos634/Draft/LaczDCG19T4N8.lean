-- Draft/LaczDCG19T4N8.lean -- DCG 19 Thm 4, true-vertex form (step 8): the number of true (non-straight) vertices `nTrue`; it is invariant under rotation and under `delLast`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N7

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

/-- vertex `i` is a true vertex: the turn there is not straight. -/
def isTrue {n : ℕ} [NeZero n] (P : SimpleLoop n) (i : Fin n) : Prop := oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0

/-- number of true vertices -/
noncomputable def nTrue {n : ℕ} [NeZero n] (P : SimpleLoop n) : ℕ := (Finset.univ.filter (fun i : Fin n => isTrue P i)).card

theorem nTrue_rot {n : ℕ} [NeZero n] (P : SimpleLoop n) (s : Fin n) : nTrue (rotLoop P s) = nTrue P := by
  unfold nTrue
  refine Finset.card_equiv (Equiv.addRight s) ?_
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTrue, Equiv.coe_addRight]
  have e1 : i - 1 + s = i + s - 1 := by abel
  have e2 : i + 1 + s = i + s + 1 := by abel
  show oriP (P.v (i - 1 + s)) (P.v (i + s)) (P.v (i + 1 + s)) ≠ 0 ↔ _
  rw [e1, e2]

variable {j : ℕ}

theorem exists_chord (P : SimpleLoop (j + 4)) (hinj : Function.Injective P.v)
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0)) :
    ∃ s : ℝ, s ≠ 0 ∧ s ≠ 1 ∧ P.v (Fin.last (j + 3)) = P.v (Fin.last (j + 2)).castSucc + s • (P.v 0 - P.v (Fin.last (j + 2)).castSucc) := by
  obtain ⟨x, y, hx, hy, hxy, hqe⟩ := hB
  have hx' : x = 1 - y := by linarith
  subst hx'
  refine ⟨y, ?_, ?_, ?_⟩
  · intro h0
    subst h0
    have : P.v (Fin.last (j + 3)) = P.v (Fin.last (j + 2)).castSucc := by rw [← hqe]; simp
    have := hinj this
    exact absurd this (cs_ne_last _).symm
  · intro h1
    subst h1
    have : P.v (Fin.last (j + 3)) = P.v 0 := by rw [← hqe]; simp
    have := hinj this
    exact absurd this (by intro h; have := congrArg Fin.val h; simp at this)
  · rw [← hqe]; module

theorem cs_sub_one (i : Fin (j + 3)) (h : i ≠ 0) : (i.castSucc : Fin (j + 4)) - 1 = (i - 1).castSucc := by
  have hne : i - 1 ≠ Fin.last (j + 2) := by
    intro h'
    apply h
    have : i = (i - 1) + 1 := by abel
    rw [this, h', last_add_one']
  rw [sub_eq_iff_eq_add, cs_add_one _ hne, sub_add_cancel]

theorem isTrue_delLast (P : SimpleLoop (j + 4)) (hinj : Function.Injective P.v)
    (hB : P.v (Fin.last (j + 3)) ∈ segment ℝ (P.v (Fin.last (j + 2)).castSucc) (P.v 0)) (i : Fin (j + 3)) :
    isTrue (delLast P hB) i ↔ isTrue P i.castSucc := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_chord P hinj hB
  unfold isTrue
  simp only [delLast_v]
  have hlast0 : (0 : Fin (j + 3)) ≠ Fin.last (j + 2) := by
    intro h; have := congrArg Fin.val h; simp at this
  by_cases h0 : i = 0
  · subst h0
    have e1 : (0 : Fin (j + 3)) - 1 = Fin.last (j + 2) := by
      rw [sub_eq_iff_eq_add, last_add_one']
    have e2 : ((0 : Fin (j + 3)).castSucc : Fin (j + 4)) - 1 = Fin.last (j + 3) := by
      rw [Fin.castSucc_zero, sub_eq_iff_eq_add, last_add_one'']
    have e3 : ((0 : Fin (j + 3)) + 1).castSucc = ((0 : Fin (j + 3)).castSucc : Fin (j + 4)) + 1 := (cs_add_one 0 hlast0).symm
    rw [e1, e2, e3, hs, Fin.castSucc_zero]
    rw [oriP_chord_first]
    have : (1 - s) ≠ 0 := fun h => hs1 (by linarith)
    simp [this]
  · by_cases hl : i = Fin.last (j + 2)
    · subst hl
      have e1 := cs_sub_one (Fin.last (j + 2)) (by intro h; exact hlast0 h.symm)
      rw [e1, cs_last_add_one, last_add_one', Fin.castSucc_zero, hs, oriP_chord_last]
      simp [hs0]
    · rw [cs_sub_one i h0, cs_add_one i hl]

end Erdos634.Draft.LaczFormal4E
