import Erdos634.Draft.Wk56J

/-!
# Wk56K: pieces of the exact octagon: exact corners, half-plane tests, `SimTrap`, convexity, closedness

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (R_8; the construction C(8,6), x = 1, is OURS: `internal notes`).
A piece `p : PD` is the trapezoid `Pset p = frImg O (U8 d) (U8 (d+2)) (trapCoords 1 (t (1+√2)) (t √2/2))`, `t = toReal λ`, `O = (ox, oy)`.
`vtx p k` is the corner `k` scaled by 4, exactly in `Q2`.  `side_le` / `side_ge`: if `m·w ≤ r` (resp. `≥ r`) at the four exact corners, `Pset p` lies in `{⟪m,z⟫ ≤ r/4}`.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38 MeasureTheory Q2
open scoped RealInnerProductSpace Pointwise ENNReal

@[simp] theorem toReal_one' : toReal (1 : Q2) = 1 := by
  have : (1 : Q2) = ⟨1, 0⟩ := rfl
  rw [this, toReal_mk]; simp
@[simp] theorem toReal_two' : toReal (2 : Q2) = 2 := by
  have : (2 : Q2) = ⟨2, 0⟩ := rfl
  rw [this, toReal_mk]; simp
@[simp] theorem toReal_four' : toReal (4 : Q2) = 4 := by
  have : (4 : Q2) = ⟨4, 0⟩ := rfl
  rw [this, toReal_mk]; simp

structure PD where
  d : Fin 8
  lam : Q2
  ox : Q2
  oy : Q2

def dotQ (m w : Q2 × Q2) : Q2 := m.1 * w.1 + m.2 * w.2

def vtx (p : PD) : Fin 4 → Q2 × Q2 :=
  ![(4 * p.ox, 4 * p.oy),
    (4 * p.ox + (2 * p.lam * ⟨1, 1⟩) * (Uq p.d).1, 4 * p.oy + (2 * p.lam * ⟨1, 1⟩) * (Uq p.d).2),
    (4 * p.ox + (p.lam * ⟨2, 1⟩) * (Uq p.d).1 + (p.lam * ⟨0, 1⟩) * (Uq (p.d + 2)).1,
     4 * p.oy + (p.lam * ⟨2, 1⟩) * (Uq p.d).2 + (p.lam * ⟨0, 1⟩) * (Uq (p.d + 2)).2),
    (4 * p.ox + (p.lam * ⟨0, 1⟩) * (Uq p.d).1 + (p.lam * ⟨0, 1⟩) * (Uq (p.d + 2)).1,
     4 * p.oy + (p.lam * ⟨0, 1⟩) * (Uq p.d).2 + (p.lam * ⟨0, 1⟩) * (Uq (p.d + 2)).2)]

noncomputable def pO (p : PD) : Plane := pt (toReal p.ox) (toReal p.oy)
noncomputable def pT (p : PD) : ℝ := toReal p.lam

/-- the piece as a framed trapezoid with `c = 1`, `b = 1 + √2`, `h = √2/2`, scale `t` -/
noncomputable def Pset (p : PD) : Set Plane :=
  frImg (pO p) (U8 p.d) (U8 (p.d + 2)) (trapCoords 1 (pT p * (1 + Real.sqrt 2)) (pT p * (Real.sqrt 2 / 2)))

theorem pT_ge {p : PD} (h : nonneg (p.lam - 1) = true) : 1 ≤ pT p := by
  have := nonneg_sound h
  unfold pT
  simp only [toReal_sub, toReal_ofNat] at this
  norm_num at this
  linarith

theorem Pset_simtrap {p : PD} (h : nonneg (p.lam - 1) = true) :
    SimTrap 1 (1 + Real.sqrt 2) (Real.sqrt 2 / 2) (Pset p) := by
  obtain ⟨a, b, c⟩ := U8_orth p.d
  exact ⟨pO p, U8 p.d, U8 (p.d + 2), pT p, by linarith [pT_ge h], a, b, c, rfl⟩

theorem Pset_convex {p : PD} : Convex ℝ (Pset p) := by
  obtain ⟨a, b, c⟩ := U8_orth p.d
  exact frImg_convex a b c (trapCoords_convex _ _ _)

theorem Pset_closed {p : PD} (h : nonneg (p.lam - 1) = true) : IsClosed (Pset p) := by
  have hp := sq2_pos
  have := pT_ge h
  exact frImg_closed _ _ _ (trapCoords_compact zero_le_one (by positivity))

theorem corner_inner (p : PD) (m : Q2 × Q2) :
    ⟪pt (toReal m.1) (toReal m.2), pO p⟫ = toReal (dotQ m (vtx p 0)) / 4 ∧
    ⟪pt (toReal m.1) (toReal m.2), pO p + (pT p * (1 + Real.sqrt 2)) • U8 p.d⟫ = toReal (dotQ m (vtx p 1)) / 4 ∧
    ⟪pt (toReal m.1) (toReal m.2), pO p + (pT p * (1 + Real.sqrt 2) - (pT p * (Real.sqrt 2 / 2)) * 1) • U8 p.d +
      (pT p * (Real.sqrt 2 / 2)) • U8 (p.d + 2)⟫ = toReal (dotQ m (vtx p 2)) / 4 ∧
    ⟪pt (toReal m.1) (toReal m.2), pO p + ((pT p * (Real.sqrt 2 / 2)) * 1) • U8 p.d +
      (pT p * (Real.sqrt 2 / 2)) • U8 (p.d + 2)⟫ = toReal (dotQ m (vtx p 3)) / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pO, pT, U8, dotQ, vtx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, toReal_add, toReal_mul, toReal_one', toReal_two', toReal_four', toReal_mk]
    push_cast
    ring

theorem side_le {p : PD} (hl : nonneg (p.lam - 1) = true) (m : Q2 × Q2) (r : Q2)
    (hm : ∀ k : Fin 4, nonneg (r - dotQ m (vtx p k)) = true) :
    Pset p ⊆ {z | ⟪pt (toReal m.1) (toReal m.2), z⟫ ≤ toReal r / 4} := by
  have hp := sq2_pos
  have ht := pT_ge hl
  obtain ⟨c0, c1, c2, c3⟩ := corner_inner p m
  have g : ∀ k : Fin 4, toReal (dotQ m (vtx p k)) / 4 ≤ toReal r / 4 := by
    intro k
    have := nonneg_sound (hm k)
    rw [toReal_sub] at this
    linarith
  refine frImg_trap_subset (c := 1) (by norm_num) (by positivity) (by nlinarith) ?_ ?_ ?_ ?_
  · rw [c0]; exact g 0
  · rw [c1]; exact g 1
  · rw [c2]; exact g 2
  · rw [c3]; exact g 3

theorem side_ge {p : PD} (hl : nonneg (p.lam - 1) = true) (m : Q2 × Q2) (r : Q2)
    (hm : ∀ k : Fin 4, nonneg (dotQ m (vtx p k) - r) = true) :
    Pset p ⊆ {z | toReal r / 4 ≤ ⟪pt (toReal m.1) (toReal m.2), z⟫} := by
  have hp := sq2_pos
  have ht := pT_ge hl
  obtain ⟨c0, c1, c2, c3⟩ := corner_inner p m
  have g : ∀ k : Fin 4, toReal r / 4 ≤ toReal (dotQ m (vtx p k)) / 4 := by
    intro k
    have := nonneg_sound (hm k)
    rw [toReal_sub] at this
    linarith
  refine frImg_trap_subset_ge (c := 1) (by norm_num) (by positivity) (by nlinarith) ?_ ?_ ?_ ?_
  · rw [c0]; exact g 0
  · rw [c1]; exact g 1
  · rw [c2]; exact g 2
  · rw [c3]; exact g 3

end Erdos634.Draft.Wk56
