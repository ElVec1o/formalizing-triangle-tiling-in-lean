import Erdos634.Draft.Wk36C1
import Erdos634.Draft.Wk36A
import Erdos634.Draft.Wk35VII
import Erdos634.Draft.LaczFormal9z3

/-!
# Wk43A: the 60-degree lattice frame and the unit cells (DCG 48 (2012), Theorem 2.1 (viii) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (viii), existence proof p. 336: "A can be decomposed into congruent regular
triangles"); skew-coordinate pattern of Wk36C1.

* `Fr u w eps`: a frame (`|u| = |w| = eps`, `<u,w> = eps^2/2`, `cross2 u w > 0`), i.e. `w = Rot60 u`; `dist_pq_sq`: `|dp u + dq w|^2 = eps^2 (dp^2 + dq^2 + dp dq)`.
* `cvert t a b`: the three integer vertices of the up (`t = false`) / down (`t = true`) unit cell at `(a, b)`; `cellPoly`: the cell as a `ConvPoly 3`;
  `cellPoly_mem`: its carrier is the set of `pq V0 u w p q` with the three linear inequalities `cellIneq`; sides all `eps`, angles all equal (`cellPoly_side`, `cellPoly_angle`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk36 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk43

structure Fr (u w : Plane) (ε : ℝ) : Prop where
  hε : 0 < ε
  uu : u 0 ^ 2 + u 1 ^ 2 = ε ^ 2
  ww : w 0 ^ 2 + w 1 ^ 2 = ε ^ 2
  uw : u 0 * w 0 + u 1 * w 1 = ε ^ 2 / 2
  K : 0 < cross2 u w

theorem pq_apply0 (V0 u w : Plane) (p q : ℝ) : pq V0 u w p q 0 = V0 0 + p * u 0 + q * w 0 := by
  simp [pq]

theorem pq_apply1 (V0 u w : Plane) (p q : ℝ) : pq V0 u w p q 1 = V0 1 + p * u 1 + q * w 1 := by
  simp [pq]

theorem dist_pq_sq {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (p q p' q' : ℝ) :
    dist (pq V0 u w p q) (pq V0 u w p' q') ^ 2 = ε ^ 2 * ((p - p') ^ 2 + (q - q') ^ 2 + (p - p') * (q - q')) := by
  rw [dist_plane, Real.sq_sqrt (by positivity), pq_apply0, pq_apply0, pq_apply1, pq_apply1]
  have h1 := F.uu
  have h2 := F.ww
  have h3 := F.uw
  linear_combination (p - p') ^ 2 * h1 + (q - q') ^ 2 * h2 + 2 * (p - p') * (q - q') * h3

/-- vertices of the unit cell: `t = false` up cell `(a,b),(a+1,b),(a,b+1)`; `t = true` down cell `(a+1,b),(a+1,b+1),(a,b+1)` (both counterclockwise). -/
def cvert (t : Bool) (a b : ℤ) : Fin 3 → ℤ × ℤ :=
  if t then ![(a + 1, b), (a + 1, b + 1), (a, b + 1)] else ![(a, b), (a + 1, b), (a, b + 1)]

theorem cvert_det (t : Bool) (a b : ℤ) (k : Fin 3) :
    ((cvert t a b (k + 1)).1 - (cvert t a b k).1) * ((cvert t a b (k + 2)).2 - (cvert t a b k).2) -
      ((cvert t a b (k + 1)).2 - (cvert t a b k).2) * ((cvert t a b (k + 2)).1 - (cvert t a b k).1) = 1 := by
  cases t <;> fin_cases k <;> simp [cvert] <;> try ring

theorem cvert_norm (t : Bool) (a b : ℤ) (k : Fin 3) :
    ((cvert t a b (k + 1)).1 - (cvert t a b k).1) ^ 2 + ((cvert t a b (k + 1)).2 - (cvert t a b k).2) ^ 2 +
      ((cvert t a b (k + 1)).1 - (cvert t a b k).1) * ((cvert t a b (k + 1)).2 - (cvert t a b k).2) = 1 := by
  cases t <;> fin_cases k <;> simp [cvert] <;> try ring

noncomputable def cellPt (V0 u w : Plane) (t : Bool) (a b : ℤ) (k : Fin 3) : Plane :=
  pq V0 u w ((cvert t a b k).1 : ℝ) ((cvert t a b k).2 : ℝ)

theorem cell_cross {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (t : Bool) (a b : ℤ) (k : Fin 3) (p q : ℝ) :
    cross2 (cellPt V0 u w t a b (k + 1) - cellPt V0 u w t a b k) (pq V0 u w p q - cellPt V0 u w t a b k) =
      (((cvert t a b (k + 1)).1 - (cvert t a b k).1 : ℝ) * (q - (cvert t a b k).2) -
        ((cvert t a b (k + 1)).2 - (cvert t a b k).2 : ℝ) * (p - (cvert t a b k).1)) * cross2 u w :=
  cond_pq V0 (cellPt V0 u w t a b k) (cellPt V0 u w t a b (k + 1)) (pq V0 u w p q) _ _ _ _ _ _ rfl rfl rfl

noncomputable def cellPoly {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (t : Bool) (a b : ℤ) : ConvPoly 3 where
  v := cellPt V0 u w t a b
  three_le := le_refl 3
  left := by
    intro i j hji hji1
    have hj : j = i + 2 := by revert i j; decide
    subst hj
    rw [show cellPt V0 u w t a b (i + 2) = pq V0 u w ((cvert t a b (i + 2)).1 : ℝ) ((cvert t a b (i + 2)).2 : ℝ) from rfl,
      cell_cross F V0 t a b i]
    have hd : (((cvert t a b (i + 1)).1 - (cvert t a b i).1 : ℝ) * ((cvert t a b (i + 2)).2 - (cvert t a b i).2) -
        ((cvert t a b (i + 1)).2 - (cvert t a b i).2 : ℝ) * ((cvert t a b (i + 2)).1 - (cvert t a b i).1)) = 1 := by
      have := cvert_det t a b i
      exact_mod_cast this
    rw [hd, one_mul]
    exact F.K

/-- the cell inequalities in skew coordinates. -/
def cellIneq : Bool → ℤ → ℤ → ℝ → ℝ → Prop
  | false, a, b, p, q => (a : ℝ) ≤ p ∧ (b : ℝ) ≤ q ∧ p + q ≤ a + b + 1
  | true, a, b, p, q => p ≤ a + 1 ∧ q ≤ b + 1 ∧ (a : ℝ) + b + 1 ≤ p + q

theorem cellPoly_mem {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (t : Bool) (a b : ℤ) (p q : ℝ) :
    pq V0 u w p q ∈ (cellPoly F V0 t a b).carrier ↔ cellIneq t a b p q := by
  have hK := F.K
  have key : ∀ k : Fin 3, 0 ≤ cross2 ((cellPoly F V0 t a b).v (k + 1) - (cellPoly F V0 t a b).v k)
      (pq V0 u w p q - (cellPoly F V0 t a b).v k) ↔
      0 ≤ (((cvert t a b (k + 1)).1 - (cvert t a b k).1 : ℝ) * (q - (cvert t a b k).2) -
        ((cvert t a b (k + 1)).2 - (cvert t a b k).2 : ℝ) * (p - (cvert t a b k).1)) := by
    intro k
    show 0 ≤ cross2 (cellPt V0 u w t a b (k + 1) - cellPt V0 u w t a b k) (pq V0 u w p q - cellPt V0 u w t a b k) ↔ _
    rw [cell_cross F V0 t a b k]
    exact mul_nonneg_iff_of_pos_right hK
  show (∀ k : Fin 3, 0 ≤ cross2 ((cellPoly F V0 t a b).v (k + 1) - (cellPoly F V0 t a b).v k)
      (pq V0 u w p q - (cellPoly F V0 t a b).v k)) ↔ _
  simp only [key]
  have hall : ∀ P : Fin 3 → Prop, (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 := by
    intro P
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ k; fin_cases k <;> assumption
  rw [hall]
  cases t
  · constructor
    · rintro ⟨h0, h1, h2⟩
      simp [cvert] at h0 h1 h2
      simp only [cellIneq]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · intro h
      simp only [cellIneq] at h
      obtain ⟨h0, h1, h2⟩ := h
      refine ⟨?_, ?_, ?_⟩ <;> simp [cvert] <;> linarith
  · constructor
    · rintro ⟨h0, h1, h2⟩
      simp [cvert] at h0 h1 h2
      simp only [cellIneq]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · intro h
      simp only [cellIneq] at h
      obtain ⟨h0, h1, h2⟩ := h
      refine ⟨?_, ?_, ?_⟩ <;> simp [cvert] <;> linarith


theorem cellPoly_side {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (t : Bool) (a b : ℤ) (i : Fin 3) :
    (cellPoly F V0 t a b).side i = ε := by
  unfold ConvPoly.side
  have h : dist ((cellPoly F V0 t a b).v i) ((cellPoly F V0 t a b).v (i + 1)) ^ 2 = ε ^ 2 := by
    show dist (pq V0 u w ((cvert t a b i).1 : ℝ) ((cvert t a b i).2 : ℝ))
      (pq V0 u w ((cvert t a b (i + 1)).1 : ℝ) ((cvert t a b (i + 1)).2 : ℝ)) ^ 2 = ε ^ 2
    rw [dist_pq_sq F]
    have := cvert_norm t a b i
    have h' : (((cvert t a b i).1 : ℝ) - (cvert t a b (i + 1)).1) ^ 2 + (((cvert t a b i).2 : ℝ) - (cvert t a b (i + 1)).2) ^ 2 +
        (((cvert t a b i).1 : ℝ) - (cvert t a b (i + 1)).1) * (((cvert t a b i).2 : ℝ) - (cvert t a b (i + 1)).2) = 1 := by
      have e : (((cvert t a b (i + 1)).1 - (cvert t a b i).1 : ℤ) : ℝ) ^ 2 + (((cvert t a b (i + 1)).2 - (cvert t a b i).2 : ℤ) : ℝ) ^ 2 +
          (((cvert t a b (i + 1)).1 - (cvert t a b i).1 : ℤ) : ℝ) * (((cvert t a b (i + 1)).2 - (cvert t a b i).2 : ℤ) : ℝ) = 1 := by
        exact_mod_cast this
      push_cast at e
      linarith
    rw [h']; ring
  have hnn : 0 ≤ dist ((cellPoly F V0 t a b).v i) ((cellPoly F V0 t a b).v (i + 1)) := dist_nonneg
  nlinarith [F.hε, sq_nonneg (dist ((cellPoly F V0 t a b).v i) ((cellPoly F V0 t a b).v (i + 1)) - ε)]

end Erdos634.Draft.Wk43
