import Mathlib

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (ii) / Cor. 7.3, BM-L75, STEP R4d(G): the finite chain argument (pure combinatorics)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (ii), Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`no_boundary_chain`: for any relation `Lk` ("is a link `x -> y`"), a finite set `F` containing every head, a "boundary" predicate `B` that no head satisfies, if (a) every head has a successor link,
(b) links have unique tails (in-degree at most one), and (c) some boundary point `q` starts a link, then `False`.  This replaces the printed degree count "total in-degree = total out-degree" by a
pigeonhole on the forward chain `q = x0 -> x1 -> x2 -> ...`; it needs the SAME three inputs (out >= 1 after an incoming link; in-degree <= 1; links never end on the boundary).
-/

namespace Erdos634.Draft.BeesonL85

theorem no_boundary_chain {V : Type*} (Lk : V → V → Prop) (F : Set V) (hF : F.Finite) (B : V → Prop)
    (hnext : ∀ x y, Lk x y → ∃ z, Lk y z) (hinj : ∀ x x' y, Lk x y → Lk x' y → x = x')
    (hhead : ∀ x y, Lk x y → y ∈ F ∧ ¬ B y) {q : V} (hq : B q) (hstart : ∃ r, Lk q r) : False := by
  classical
  let S := {x : V // ∃ z, Lk x z}
  let step : S → S := fun x =>
    ⟨Classical.choose x.2, hnext _ _ (Classical.choose_spec x.2)⟩
  have hstep : ∀ x : S, Lk x.1 (step x).1 := fun x => Classical.choose_spec x.2
  let s : ℕ → S := fun n => step^[n] ⟨q, hstart⟩
  have hs0 : (s 0).1 = q := rfl
  have hsucc : ∀ n, s (n + 1) = step (s n) := fun n => Function.iterate_succ_apply' step n _
  have hLk : ∀ n, Lk (s n).1 (s (n + 1)).1 := fun n => by rw [hsucc]; exact hstep _
  have hF' : ∀ n, (s (n + 1)).1 ∈ F := fun n => (hhead _ _ (hLk n)).1
  have hnB : ∀ n, ¬ B (s (n + 1)).1 := fun n => (hhead _ _ (hLk n)).2
  haveI : Finite F := hF.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨(s (n + 1)).1, hF' n⟩ : F))
  have heq' : (s (i + 1)).1 = (s (j + 1)).1 := Subtype.mk.inj heq
  have key : ∀ k d, (s (k + 1)).1 = (s (d + k + 1)).1 → (s 0).1 = (s d).1 := by
    intro k
    induction k with
    | zero =>
      intro d h
      have h1 : Lk (s d).1 (s (0 + 1)).1 := by
        have := hLk d
        rw [show d + 1 = 0 + 1 + d from by omega] at this
        simpa [Nat.add_comm, h] using this
      exact hinj _ _ _ (hLk 0) h1
    | succ k ih =>
      intro d h
      have h1 : Lk (s (d + k + 1)).1 (s (k + 1 + 1)).1 := by
        have := hLk (d + k + 1)
        rw [show d + k + 1 + 1 = d + (k + 1) + 1 from by omega, ← h] at this
        exact this
      have h2 := hinj _ _ _ (hLk (k + 1)) h1
      exact ih d h2
  have fin : ∀ i j, i < j → (s (i + 1)).1 = (s (j + 1)).1 → False := by
    intro i j hlt h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h' : (s (i + 1)).1 = (s ((d + 1) + i + 1)).1 := by
      rw [h]; congr 3; omega
    have := key i (d + 1) h'
    exact hnB d (by rw [← this, hs0]; exact hq)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact fin i j hlt heq'
  · exact fin j i hgt heq'.symm

end Erdos634.Draft.BeesonL85

#print axioms Erdos634.Draft.BeesonL85.no_boundary_chain
