import Erdos634.Draft.Wk43E3
import Erdos634.Draft.Wk43E2

/-!
# Wk58A: unit lattice cells of an arbitrary skew frame, as `Tri`s with SLOT-ordered vertices (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Sect. 2, existence proof of (v), pp. 334-335); skew-coordinate pattern Wk36C1, Wk43A/E3
(there for the 60-degree frame; here only `0 < cross2 u w` is used).

`fcell hK V t a b`: the up (`t = false`: `P(a,b), P(a+1,b), P(a,b+1)`) or down (`t = true`: `P(a+1,b+1), P(a,b+1), P(a+1,b)`) unit cell of the frame `(V, u, w)`, as a
`Tri` whose vertex `k` is the SLOT `k` (the down cell is the point reflection of the up cell: slot `k` of one is the image of slot `k` of the other).
`mem_fcell`: its carrier in skew coordinates is `cellIneq`.  `disj_fcell`: distinct cells have disjoint interiors.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk36 Erdos634.Draft.Wk43

namespace Erdos634.Draft.Wk58

/-- slot vertices (integer lattice coordinates) of the cell `(t, a, b)`. -/
def svert (t : Bool) (a b : ℤ) : Fin 3 → ℤ × ℤ :=
  if t then ![(a + 1, b + 1), (a, b + 1), (a + 1, b)] else ![(a, b), (a + 1, b), (a, b + 1)]

theorem svert_det (t : Bool) (a b : ℤ) :
    ((svert t a b 1).1 - (svert t a b 0).1) * ((svert t a b 2).2 - (svert t a b 0).2) -
      ((svert t a b 1).2 - (svert t a b 0).2) * ((svert t a b 2).1 - (svert t a b 0).1) = 1 := by
  cases t <;> simp [svert] <;> ring

noncomputable def sPt (V u w : Plane) (t : Bool) (a b : ℤ) (k : Fin 3) : Plane :=
  pq V u w ((svert t a b k).1 : ℝ) ((svert t a b k).2 : ℝ)

theorem sPt_cross {u w : Plane} (V : Plane) (t : Bool) (a b : ℤ) (k : Fin 3) (p q : ℝ) :
    cross2 (sPt V u w t a b (k + 1) - sPt V u w t a b k) (pq V u w p q - sPt V u w t a b k) =
      (((svert t a b (k + 1)).1 - (svert t a b k).1 : ℝ) * (q - (svert t a b k).2) -
        ((svert t a b (k + 1)).2 - (svert t a b k).2 : ℝ) * (p - (svert t a b k).1)) * cross2 u w :=
  cond_pq V (sPt V u w t a b k) (sPt V u w t a b (k + 1)) (pq V u w p q) _ _ _ _ _ _ rfl rfl rfl

theorem fcell_pos {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (t : Bool) (a b : ℤ) :
    0 < cross2 (sPt V u w t a b 1 - sPt V u w t a b 0) (sPt V u w t a b 2 - sPt V u w t a b 0) := by
  have h := sPt_cross (u := u) (w := w) V t a b 0 (((svert t a b 2).1 : ℤ) : ℝ) (((svert t a b 2).2 : ℤ) : ℝ)
  have e : (0 : Fin 3) + 1 = 1 := by decide
  rw [e] at h
  have h2 : sPt V u w t a b 2 = pq V u w (((svert t a b 2).1 : ℤ) : ℝ) (((svert t a b 2).2 : ℤ) : ℝ) := rfl
  rw [← h2] at h
  rw [h]
  have hd := svert_det t a b
  have hd' : (((svert t a b 1).1 : ℝ) - (svert t a b 0).1) * (((svert t a b 2).2 : ℝ) - (svert t a b 0).2) -
      (((svert t a b 1).2 : ℝ) - (svert t a b 0).2) * (((svert t a b 2).1 : ℝ) - (svert t a b 0).1) = 1 := by
    exact_mod_cast hd
  rw [hd', one_mul]
  exact hK

/-- the unit cell as a triangle with slot-ordered vertices. -/
noncomputable def fcell {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (t : Bool) (a b : ℤ) : Tri :=
  triOf (sPt V u w t a b 0) (sPt V u w t a b 1) (sPt V u w t a b 2) (fcell_pos hK V t a b)

theorem fcell_pts {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (t : Bool) (a b : ℤ) (k : Fin 3) :
    (fcell hK V t a b).pts k = sPt V u w t a b k := by
  unfold fcell triOf
  fin_cases k <;> rfl

theorem mem_fcell {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (t : Bool) (a b : ℤ) (p q : ℝ) :
    pq V u w p q ∈ (fcell hK V t a b).carrier ↔ cellIneq t a b p q := by
  unfold fcell
  rw [triOf_carrier]
  have c0 := sPt_cross (u := u) (w := w) V t a b 0 p q
  have c1 := sPt_cross (u := u) (w := w) V t a b 1 p q
  have c2 := sPt_cross (u := u) (w := w) V t a b 2 p q
  have e1 : (0 : Fin 3) + 1 = 1 := by decide
  have e2 : (1 : Fin 3) + 1 = 2 := by decide
  have e3 : (2 : Fin 3) + 1 = 0 := by decide
  rw [e1] at c0
  rw [e2] at c1
  rw [e3] at c2
  rw [c0, c1, c2]
  have key : ∀ X : ℝ, 0 ≤ X * cross2 u w ↔ 0 ≤ X := fun X => mul_nonneg_iff_of_pos_right hK
  simp only [key]
  cases t
  · simp only [svert, cellIneq]
    simp
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · simp only [svert, cellIneq]
    simp
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem fcell_closed {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (t : Bool) (a b : ℤ) :
    IsClosed (fcell hK V t a b).carrier :=
  (fcell hK V t a b).isCompact.isClosed

/-- the carrier of the cell `c = (t, a, b)`. -/
noncomputable def cset {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (c : Bool × ℤ × ℤ) : Set Plane :=
  (fcell hK V c.1 c.2.1 c.2.2).carrier

theorem sep_fcell {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (c1 c2 : Bool × ℤ × ℤ) (α β r : ℝ) (hαβ : α ≠ 0 ∨ β ≠ 0)
    (h1 : ∀ p q, cellIneq c1.1 c1.2.1 c1.2.2 p q → α * q - β * p ≤ r)
    (h2 : ∀ p q, cellIneq c2.1 c2.2.1 c2.2.2 p q → r ≤ α * q - β * p) :
    Disjoint (interior (cset hK V c1)) (interior (cset hK V c2)) :=
  sep_pq hK V α β hαβ _ _ r (fun p q hm => h1 p q ((mem_fcell hK V _ _ _ p q).mp hm))
    (fun p q hm => h2 p q ((mem_fcell hK V _ _ _ p q).mp hm))

theorem disj_fcell {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (c1 c2 : Bool × ℤ × ℤ) (h : c1 ≠ c2) :
    Disjoint (interior (cset hK V c1)) (interior (cset hK V c2)) := by
  obtain ⟨t1, a1, b1⟩ := c1
  obtain ⟨t2, a2, b2⟩ := c2
  by_cases h1 : a1 + 1 ≤ a2
  · have h1' : (a1 : ℝ) + 1 ≤ a2 := by exact_mod_cast h1
    refine sep_fcell hK V _ _ 0 (-1) (a2 : ℝ) (Or.inr (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)
    · have := cellIneq_box hm; simp only at this; linarith [this.1, this.2.1]
    · have := cellIneq_box hm; simp only at this; linarith [this.1, this.2.1]
  by_cases h2 : a2 + 1 ≤ a1
  · have h2' : (a2 : ℝ) + 1 ≤ a1 := by exact_mod_cast h2
    refine (sep_fcell hK V (t2, a2, b2) (t1, a1, b1) 0 (-1) (a1 : ℝ) (Or.inr (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)).symm
    · have := cellIneq_box hm; simp only at this; linarith [this.1, this.2.1]
    · have := cellIneq_box hm; simp only at this; linarith [this.1, this.2.1]
  by_cases h3 : b1 + 1 ≤ b2
  · have h3' : (b1 : ℝ) + 1 ≤ b2 := by exact_mod_cast h3
    refine sep_fcell hK V _ _ 1 0 (b2 : ℝ) (Or.inl (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)
    · have := cellIneq_box hm; simp only at this; linarith [this.2.2.1, this.2.2.2]
    · have := cellIneq_box hm; simp only at this; linarith [this.2.2.1, this.2.2.2]
  by_cases h4 : b2 + 1 ≤ b1
  · have h4' : (b2 : ℝ) + 1 ≤ b1 := by exact_mod_cast h4
    refine (sep_fcell hK V (t2, a2, b2) (t1, a1, b1) 1 0 (b1 : ℝ) (Or.inl (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)).symm
    · have := cellIneq_box hm; simp only at this; linarith [this.2.2.1, this.2.2.2]
    · have := cellIneq_box hm; simp only at this; linarith [this.2.2.1, this.2.2.2]
  have ha : a1 = a2 := by omega
  have hb : b1 = b2 := by omega
  subst ha hb
  cases t1 <;> cases t2
  · exact absurd rfl h
  · refine sep_fcell hK V _ _ 1 (-1) ((a1 : ℝ) + b1 + 1) (Or.inl (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)
    · simp only [cellIneq] at hm; linarith [hm.1, hm.2.1, hm.2.2]
    · simp only [cellIneq] at hm; linarith [hm.1, hm.2.1, hm.2.2]
  · refine (sep_fcell hK V (false, a1, b1) (true, a1, b1) 1 (-1) ((a1 : ℝ) + b1 + 1) (Or.inl (by norm_num)) (fun p q hm => ?_) (fun p q hm => ?_)).symm
    · simp only [cellIneq] at hm; linarith [hm.1, hm.2.1, hm.2.2]
    · simp only [cellIneq] at hm; linarith [hm.1, hm.2.1, hm.2.2]
  · exact absurd rfl h

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.mem_fcell
#print axioms Erdos634.Draft.Wk58.disj_fcell
