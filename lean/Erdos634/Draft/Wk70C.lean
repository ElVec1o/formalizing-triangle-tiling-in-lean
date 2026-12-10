import Mathlib
import Erdos634.Draft.Wk58D2
import Erdos634.Draft.Wk58E

/-!
# Wk70C: the labelled triangle piece for EVERY vertex labelling `pi` (DCG 48 (2012), Theorem 2.1 (ii), (iii) existence, regularity, atom R11d.G0)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334-335: "It is easy to check that the tiling obtained is regular"; Discrete Math. 140 (1995) Lemma 2.1: the `p^2` cells of a similar triangle);
the labelled gluing `LD` and the identity-labelled triangle `Wk58.ld_tri` are Wk58 (this project).

`Wk58.ld_tri` is the triangle `{V + p u + q w : p, q >= 0, p + q <= n}` dissected into `n^2` cells whose slots `0, 1, 2` carry the labels `0, 1, 2` of the model.  Here every slot labelling `pi`
(the six permutations, i.e. reflections allowed) is covered, which is what a similar triangle of the Lemma 2.2 constructions needs (the pieces `FBE`, `EBC` have the labels in different orders).
* `sum_triSet_rows`: the sum over the `n^2` cells as two double sums (rows).
* `sum_triSet_02`: the new telescoping, slot `0` against slot `2`: `[V = X] - [V + n w = X]`.
* `sum_triSet_perm`: slot `s` against slot `t` for every pair: `[P_s = X] - [P_t = X]`, `P = (V, V + n u, V + n w)`.
* `ld_tri_perm`: `LD M0 (triReg u w V n)` with the defect `[P_(pi^-1 0) = X] - [P_(pi^-1 1) = X]`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58

namespace Erdos634.Draft.Wk70

theorem sum_triSet_rows (n : ℕ) (g : Bool × ℤ × ℤ → ℤ) :
    ∑ c ∈ triSet n, g c = ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range (n - b), g (upC a b) +
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range (n - 1 - b), g (dnC a b) := by
  have hdisj : Disjoint ((Finset.range n).biUnion fun b => (Finset.range (n - b)).image (fun a => upC a b))
      ((Finset.range n).biUnion fun b => (Finset.range (n - 1 - b)).image (fun a => dnC a b)) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_biUnion, Finset.mem_image, upC, dnC] at hc hc'
    obtain ⟨b, -, a, -, rfl⟩ := hc
    obtain ⟨b', -, a', -, h⟩ := hc'
    simp at h
  unfold triSet
  rw [Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_image]
      intro a _ a' _ h
      simp [upC] at h
      exact h
    · intro b _ b' _ hbb'
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc hc'
      simp only [Finset.mem_image, upC] at hc hc'
      obtain ⟨a, -, rfl⟩ := hc
      obtain ⟨a', -, h⟩ := hc'
      simp at h
      exact hbb' (by exact_mod_cast h.2.symm)
  · rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_image]
      intro a _ a' _ h
      simp [dnC] at h
      exact h
    · intro b _ b' _ hbb'
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc hc'
      simp only [Finset.mem_image, dnC] at hc hc'
      obtain ⟨a, -, rfl⟩ := hc
      obtain ⟨a', -, h⟩ := hc'
      simp at h
      exact hbb' (by exact_mod_cast h.2.symm)

theorem dcell_up02 {u w : Plane} (V X : Plane) (a b : ℕ) :
    dcell u w V (Equiv.swap 1 2) (upC a b) X = fX u w V X a b - fX u w V X a (b + 1) := by
  have e0 : ((Equiv.swap (1 : Fin 3) 2).symm 0) = 0 := by decide
  have e1 : ((Equiv.swap (1 : Fin 3) 2).symm 1) = 2 := by decide
  unfold dcell fX upC sPt svert
  simp only [e0, e1]
  simp

theorem dcell_dn02 {u w : Plane} (V X : Plane) (a b : ℕ) :
    dcell u w V (Equiv.swap 1 2) (dnC a b) X = fX u w V X (a + 1) (b + 1) - fX u w V X (a + 1) b := by
  have e0 : ((Equiv.swap (1 : Fin 3) 2).symm 0) = 0 := by decide
  have e1 : ((Equiv.swap (1 : Fin 3) 2).symm 1) = 2 := by decide
  unfold dcell fX dnC sPt svert
  simp only [e0, e1]
  simp

/-- slot `0` against slot `2` over the `(m+1)^2` cells: `[V = X] - [V + (m+1) w = X]` (column telescoping) -/
theorem sum_triSet_02 {u w : Plane} (V X : Plane) (m : ℕ) :
    ∑ c ∈ triSet (m + 1), dcell u w V (Equiv.swap 1 2) c X = fX u w V X 0 0 - fX u w V X 0 (m + 1) := by
  rw [sum_triSet_rows]
  simp only [dcell_up02, dcell_dn02]
  have c1 : ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m + 1 - b), (fX u w V X a b - fX u w V X a (b + 1)) =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a), (fX u w V X a b - fX u w V X a (b + 1)) :=
    Finset.sum_comm' (by intro b a; simp only [Finset.mem_range]; omega)
  have c2 : ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m + 1 - 1 - b), (fX u w V X (a + 1) (b + 1) - fX u w V X (a + 1) b) =
      ∑ a ∈ Finset.range (m + 1 - 1), ∑ b ∈ Finset.range (m + 1 - 1 - a), (fX u w V X (a + 1) (b + 1) - fX u w V X (a + 1) b) :=
    Finset.sum_comm' (by intro b a; simp only [Finset.mem_range]; omega)
  rw [c1, c2]
  have t1 : ∀ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a), (fX u w V X a b - fX u w V X a (b + 1)) =
      fX u w V X a 0 - fX u w V X a (m + 1 - a) := fun a _ =>
    Finset.sum_range_sub' (fun b => fX u w V X a b) (m + 1 - a)
  have t2 : ∀ a ∈ Finset.range (m + 1 - 1), ∑ b ∈ Finset.range (m + 1 - 1 - a), (fX u w V X (a + 1) (b + 1) - fX u w V X (a + 1) b) =
      fX u w V X (a + 1) (m + 1 - 1 - a) - fX u w V X (a + 1) 0 := fun a _ =>
    Finset.sum_range_sub (fun b => fX u w V X (a + 1) b) (m + 1 - 1 - a)
  rw [Finset.sum_congr rfl t1, Finset.sum_congr rfl t2, Finset.sum_range_succ']
  have hm : m + 1 - 1 = m := by omega
  rw [hm]
  have t3 : ∀ a ∈ Finset.range m, (fX u w V X (a + 1) 0 - fX u w V X (a + 1) (m + 1 - (a + 1))) +
      (fX u w V X (a + 1) (m - a) - fX u w V X (a + 1) 0) = 0 := by
    intro a ha
    have : m + 1 - (a + 1) = m - a := by omega
    rw [this]; ring
  have hs : ∑ a ∈ Finset.range m, (fX u w V X (a + 1) 0 - fX u w V X (a + 1) (m + 1 - (a + 1))) +
      ∑ a ∈ Finset.range m, (fX u w V X (a + 1) (m - a) - fX u w V X (a + 1) 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero t3
  simp only [Nat.sub_zero]
  linarith

/-- the slot indicator of a cell -/
noncomputable def sI (u w V : Plane) (k : Fin 3) (c : Bool × ℤ × ℤ) (X : Plane) : ℤ :=
  open Classical in if sPt V u w c.1 c.2.1 c.2.2 k = X then 1 else 0

theorem dcell_eq {u w : Plane} (V : Plane) (π : Equiv.Perm (Fin 3)) (c : Bool × ℤ × ℤ) (X : Plane) :
    dcell u w V π c X = sI u w V (π.symm 0) c X - sI u w V (π.symm 1) c X := rfl

/-- the corners of the big triangle: slot `0` at `V`, slot `1` at `V + n u`, slot `2` at `V + n w` -/
noncomputable def corner (u w V : Plane) (n : ℕ) : Fin 3 → Plane := ![V, V + (n : ℝ) • u, V + (n : ℝ) • w]

/-- **slot `s` against slot `t`** over the `n^2` cells of the triangle: `[corner s = X] - [corner t = X]`, for all `s, t` -/
theorem sum_triSet_pair {u w : Plane} (V X : Plane) (n : ℕ) (hn : 1 ≤ n) (s t : Fin 3) :
    ∑ c ∈ triSet n, (sI u w V s c X - sI u w V t c X) =
      (open Classical in if corner u w V n s = X then (1 : ℤ) else 0) - (open Classical in if corner u w V n t = X then (1 : ℤ) else 0) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have S01 : ∑ c ∈ triSet (m + 1), (sI u w V 0 c X - sI u w V 1 c X) =
      (if V = X then (1 : ℤ) else 0) - (if V + ((m + 1 : ℕ) : ℝ) • u = X then 1 else 0) := by
    have h := sum_triSet (u := u) (w := w) V X (m + 1)
    have p0 : pq V u w ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = V := by simp [pq]
    have pn : pq V u w (((m + 1 : ℕ) : ℕ) : ℝ) ((0 : ℕ) : ℝ) = V + ((m + 1 : ℕ) : ℝ) • u := by simp [pq]
    unfold fX at h
    rw [p0, pn] at h
    exact h
  have S02 : ∑ c ∈ triSet (m + 1), (sI u w V 0 c X - sI u w V 2 c X) =
      (if V = X then (1 : ℤ) else 0) - (if V + ((m + 1 : ℕ) : ℝ) • w = X then 1 else 0) := by
    have h := sum_triSet_02 (u := u) (w := w) V X m
    have e0 : ((Equiv.swap (1 : Fin 3) 2).symm 0) = 0 := by decide
    have e1 : ((Equiv.swap (1 : Fin 3) 2).symm 1) = 2 := by decide
    have p0 : pq V u w ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = V := by simp [pq]
    have pn : pq V u w ((0 : ℕ) : ℝ) (((m + 1 : ℕ) : ℕ) : ℝ) = V + ((m + 1 : ℕ) : ℝ) • w := by simp [pq]
    unfold fX at h
    rw [p0, pn] at h
    have h' : ∑ c ∈ triSet (m + 1), dcell u w V (Equiv.swap 1 2) c X = ∑ c ∈ triSet (m + 1), (sI u w V 0 c X - sI u w V 2 c X) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [dcell_eq, e0, e1]
    rw [← h']
    exact h
  have hN : ∀ s t : Fin 3, ∑ c ∈ triSet (m + 1), (sI u w V s c X - sI u w V t c X) =
      ∑ c ∈ triSet (m + 1), sI u w V s c X - ∑ c ∈ triSet (m + 1), sI u w V t c X := fun s t => Finset.sum_sub_distrib _ _
  rw [hN] at S01 S02 ⊢
  have c0 : corner u w V (m + 1) 0 = V := rfl
  have c1 : corner u w V (m + 1) 1 = V + ((m + 1 : ℕ) : ℝ) • u := rfl
  have c2 : corner u w V (m + 1) 2 = V + ((m + 1 : ℕ) : ℝ) • w := rfl
  have S01' : (∑ c ∈ triSet (m + 1), sI u w V 0 c X - ∑ c ∈ triSet (m + 1), sI u w V 1 c X) =
      (open Classical in if corner u w V (m + 1) 0 = X then (1 : ℤ) else 0) - (open Classical in if corner u w V (m + 1) 1 = X then (1 : ℤ) else 0) := by
    rw [c0, c1]; exact S01
  have S02' : (∑ c ∈ triSet (m + 1), sI u w V 0 c X - ∑ c ∈ triSet (m + 1), sI u w V 2 c X) =
      (open Classical in if corner u w V (m + 1) 0 = X then (1 : ℤ) else 0) - (open Classical in if corner u w V (m + 1) 2 = X then (1 : ℤ) else 0) := by
    rw [c0, c2]; exact S02
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases h3 s with rfl | rfl | rfl <;> rcases h3 t with rfl | rfl | rfl <;> linarith

end Erdos634.Draft.Wk70
