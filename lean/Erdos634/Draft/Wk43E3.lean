import Erdos634.Draft.Wk43C
import Erdos634.Draft.Wk36C2

/-!
# Wk43E3: distinct unit cells have disjoint interiors (DCG 48 (2012), Theorem 2.1 (viii) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 336); the separating-line lemma `Wk36C2.sep_pq`.

`disj_cells`: for cells `c1 != c2` (type `Bool`, corner `(a, b)`), `Disjoint (interior (cellSet F V0 c1)) (interior (cellSet F V0 c2))`.  Distinct integer corners are
separated by a line `p = r` or `q = r`; two cells of the same corner (up and down) by `p + q = a + b + 1`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk43

theorem cellIneq_box {t : Bool} {a b : ℤ} {p q : ℝ} (h : cellIneq t a b p q) :
    (a : ℝ) ≤ p ∧ p ≤ a + 1 ∧ (b : ℝ) ≤ q ∧ q ≤ b + 1 := by
  cases t <;> simp only [cellIneq] at h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2]

theorem sep_cells {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (c1 c2 : Bool × ℤ × ℤ) (α β r : ℝ) (hαβ : α ≠ 0 ∨ β ≠ 0)
    (h1 : ∀ p q, cellIneq c1.1 c1.2.1 c1.2.2 p q → α * q - β * p ≤ r)
    (h2 : ∀ p q, cellIneq c2.1 c2.2.1 c2.2.2 p q → r ≤ α * q - β * p) :
    Disjoint (interior (cellSet F V0 c1)) (interior (cellSet F V0 c2)) :=
  sep_pq F.K V0 α β hαβ _ _ r (fun p q hm => h1 p q ((cellPoly_mem F V0 _ _ _ p q).mp hm))
    (fun p q hm => h2 p q ((cellPoly_mem F V0 _ _ _ p q).mp hm))

theorem disj_cells {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (c1 c2 : Bool × ℤ × ℤ) (h : c1 ≠ c2) :
    Disjoint (interior (cellSet F V0 c1)) (interior (cellSet F V0 c2)) := by
  obtain ⟨t1, a1, b1⟩ := c1
  obtain ⟨t2, a2, b2⟩ := c2
  have hp : ∀ (x y : ℤ × ℤ), x ≠ y → True := fun _ _ _ => trivial
  by_cases h1 : a1 + 1 ≤ a2
  · have h1' : (a1 : ℝ) + 1 ≤ a2 := by exact_mod_cast h1
    refine sep_cells F V0 _ _ 0 (-1) (a2 : ℝ) (Or.inr (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)
    · have := cellIneq_box hm; simp only at this; linarith [this.1, this.2.1]
    · have := cellIneq_box hm; simp only at this; linarith [this.1, this.2.1]
  by_cases h2 : a2 + 1 ≤ a1
  · have h2' : (a2 : ℝ) + 1 ≤ a1 := by exact_mod_cast h2
    refine (sep_cells F V0 (t2, a2, b2) (t1, a1, b1) 0 (-1) (a1 : ℝ) (Or.inr (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)).symm
    · have := cellIneq_box hm; simp only at this; linarith [this.1, this.2.1]
    · have := cellIneq_box hm; simp only at this; linarith [this.1, this.2.1]
  by_cases h3 : b1 + 1 ≤ b2
  · have h3' : (b1 : ℝ) + 1 ≤ b2 := by exact_mod_cast h3
    refine sep_cells F V0 _ _ 1 0 (b2 : ℝ) (Or.inl (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)
    · have := cellIneq_box hm; simp only at this; linarith [this.2.2.1, this.2.2.2]
    · have := cellIneq_box hm; simp only at this; linarith [this.2.2.1, this.2.2.2]
  by_cases h4 : b2 + 1 ≤ b1
  · have h4' : (b2 : ℝ) + 1 ≤ b1 := by exact_mod_cast h4
    refine (sep_cells F V0 (t2, a2, b2) (t1, a1, b1) 1 0 (b1 : ℝ) (Or.inl (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)).symm
    · have := cellIneq_box hm; simp only at this; linarith [this.2.2.1, this.2.2.2]
    · have := cellIneq_box hm; simp only at this; linarith [this.2.2.1, this.2.2.2]
  have ha : a1 = a2 := by omega
  have hb : b1 = b2 := by omega
  subst ha hb
  cases t1 <;> cases t2
  · exact absurd rfl h
  · refine sep_cells F V0 _ _ 1 (-1) ((a1 : ℝ) + b1 + 1) (Or.inl (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)
    · simp only [cellIneq] at hm; linarith [hm.1, hm.2.1, hm.2.2]
    · simp only [cellIneq] at hm; linarith [hm.1, hm.2.1, hm.2.2]
  · refine (sep_cells F V0 (false, a1, b1) (true, a1, b1) 1 (-1) ((a1 : ℝ) + b1 + 1) (Or.inl (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)).symm
    · simp only [cellIneq] at hm; linarith [hm.1, hm.2.1, hm.2.2]
    · simp only [cellIneq] at hm; linarith [hm.1, hm.2.1, hm.2.2]
  · exact absurd rfl h

end Erdos634.Draft.Wk43

#print axioms Erdos634.Draft.Wk43.disj_cells
