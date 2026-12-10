import Erdos634.Draft.Wk56L
import Erdos634.Draft.Wk72C

/-!
# Wk72F: generic geometry of the chain pieces over an `Alg`: Chebyshev sequences, frames, exact corners

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (Thm 2: the chain of similar trapezoids `T_1(x)` in a regular `n`-gon; the exact family `C(n,k)` is OURS, `internal notes`).
Setting (`Ctx A α`): elements `tE sE xE : A.S` with `ev tE = 2 cos α`, `ev sE = 2 sin α`, `0 < ev xE`, `0 < α < π/2`.
* `recPair`, `Xd`, `Yd`: `ev (Xd d) = 2 cos (dα)`, `ev (Yd d) = 2 sin (dα)` (Chebyshev recurrence `X_{d+2} = t X_{d+1} - X_d`).
* `uR α d = (sin dα, -cos dα)`, `vR α d = (cos dα, sin dα)`: the orthonormal frame of direction `d` (rotated by `-π/2` so that the polygon normals `wvec n k` are the `vR`).
* A piece `PDg` `(d, λ, O)` is the framed trapezoid `Pset` with model `(c, b, h) = (cot α, (x + 2 cos α)/sin α, 1)` and scale `λ sin α` (so legs have length `λ`, bases `λ(x + 2cos α)`, `λ x`).
* `vtx`: the four corners times 4, exactly in `A`; `corner_inner`: `⟪m, corner⟫ = ev(dot) / 4`.
-/

namespace Erdos634.Draft.Wk72

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56
open scoped RealInnerProductSpace

section rec

variable (A : Alg) (tE : A.S)

def recPair (a0 a1 : A.S) : ℕ → A.S × A.S
  | 0 => (a0, a1)
  | k + 1 => ((recPair a0 a1 k).2, A.sub (A.mul tE (recPair a0 a1 k).2) (recPair a0 a1 k).1)

theorem recPair_ev (α : ℝ) (f : ℝ → ℝ) (hf : ∀ θ, f (θ + α) + f (θ - α) = 2 * Real.cos α * f θ)
    (a0 a1 : A.S) (h0 : A.ev a0 = 2 * f 0) (h1 : A.ev a1 = 2 * f α) (ht : A.ev tE = 2 * Real.cos α) (k : ℕ) :
    A.ev (recPair A tE a0 a1 k).1 = 2 * f (k * α) ∧ A.ev (recPair A tE a0 a1 k).2 = 2 * f ((k + 1) * α) := by
  induction k with
  | zero => exact ⟨by simpa using h0, by simpa using h1⟩
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [recPair]
      rw [i2]; push_cast; ring_nf
    · simp only [recPair, A.ev_sub, A.ev_mul, ht, i1, i2]
      have := hf ((k + 1) * α)
      have e1 : ((k + 1 : ℝ) * α + α) = ((k + 1 : ℕ) + 1 : ℝ) * α := by push_cast; ring
      have e2 : ((k + 1 : ℝ) * α - α) = (k : ℝ) * α := by ring
      rw [e1, e2] at this
      push_cast at this ⊢
      linarith

end rec

structure Ctx (A : Alg) (α : ℝ) where
  tE : A.S
  sE : A.S
  xE : A.S
  ev_t : A.ev tE = 2 * Real.cos α
  ev_s : A.ev sE = 2 * Real.sin α
  hα0 : 0 < α
  hα1 : α < Real.pi / 2
  x_pos : 0 < A.ev xE

variable {A : Alg} {α : ℝ}

theorem Ctx.sin_pos (C : Ctx A α) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi C.hα0 (by linarith [C.hα1, Real.pi_pos])

theorem Ctx.cos_pos (C : Ctx A α) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [C.hα0, Real.pi_pos], C.hα1⟩

def Xd (C : Ctx A α) (d : ℕ) : A.S := (recPair A C.tE (A.ofInt 2) C.tE d).1
def Yd (C : Ctx A α) (d : ℕ) : A.S := (recPair A C.tE A.zero C.sE d).1

theorem ev_Xd (C : Ctx A α) (d : ℕ) : A.ev (Xd C d) = 2 * Real.cos (d * α) := by
  have := (recPair_ev A C.tE α Real.cos
    (fun θ => by rw [Real.cos_add, Real.cos_sub]; ring) (A.ofInt 2) C.tE
    (by rw [A.ev_ofInt]; simp) C.ev_t C.ev_t d).1
  exact this

theorem ev_Yd (C : Ctx A α) (d : ℕ) : A.ev (Yd C d) = 2 * Real.sin (d * α) := by
  have := (recPair_ev A C.tE α Real.sin
    (fun θ => by rw [Real.sin_add, Real.sin_sub]; ring) A.zero C.sE
    (by rw [A.ev_zero]; simp) C.ev_s C.ev_t d).1
  exact this

/-- the frame vectors of direction `d` -/
noncomputable def uR (α : ℝ) (d : ℕ) : Plane := pt (Real.sin (d * α)) (-Real.cos (d * α))
noncomputable def vR (α : ℝ) (d : ℕ) : Plane := pt (Real.cos (d * α)) (Real.sin (d * α))

theorem uR_norm (α : ℝ) (d : ℕ) : ‖uR α d‖ = 1 := by
  unfold uR
  refine norm_pt_eq_one ?_
  nlinarith [Real.sin_sq_add_cos_sq ((d : ℝ) * α)]

theorem vR_norm (α : ℝ) (d : ℕ) : ‖vR α d‖ = 1 := by
  unfold vR
  refine norm_pt_eq_one ?_
  nlinarith [Real.sin_sq_add_cos_sq ((d : ℝ) * α)]

theorem uv_orth (α : ℝ) (d : ℕ) : ⟪uR α d, vR α d⟫ = 0 := by
  unfold uR vR
  rw [inner_eq]
  simp only [pt_zero, pt_one]
  ring

structure PDg (A : Alg) where
  d : ℕ
  lam : A.S
  ox : A.S
  oy : A.S

def dotA (A : Alg) (m w : A.S × A.S) : A.S := A.add (A.mul m.1 w.1) (A.mul m.2 w.2)

/-- the four corners, times 4, exactly -/
def vtx (C : Ctx A α) (p : PDg A) : Fin 4 → A.S × A.S :=
  ![(p.ox, p.oy),
    (A.add (p.ox) (A.mul (A.mul (A.ofInt 2) (A.mul p.lam (A.add C.xE C.tE))) (Yd C p.d)),
     A.sub (p.oy) (A.mul (A.mul (A.ofInt 2) (A.mul p.lam (A.add C.xE C.tE))) (Xd C p.d))),
    (A.add (A.add (p.ox) (A.mul (A.mul p.lam (A.add (A.mul (A.ofInt 2) C.xE) C.tE)) (Yd C p.d)))
       (A.mul (A.mul p.lam C.sE) (Xd C p.d)),
     A.add (A.sub (p.oy) (A.mul (A.mul p.lam (A.add (A.mul (A.ofInt 2) C.xE) C.tE)) (Xd C p.d)))
       (A.mul (A.mul p.lam C.sE) (Yd C p.d))),
    (A.add (A.add (p.ox) (A.mul (A.mul p.lam C.tE) (Yd C p.d))) (A.mul (A.mul p.lam C.sE) (Xd C p.d)),
     A.add (A.sub (p.oy) (A.mul (A.mul p.lam C.tE) (Xd C p.d))) (A.mul (A.mul p.lam C.sE) (Yd C p.d)))]

/-- model data (real): `c = cot α`, `b = (x + 2cos α)/sin α`, `h = 1` -/
noncomputable def cMod (α : ℝ) : ℝ := Real.cos α / Real.sin α
noncomputable def bMod (α x : ℝ) : ℝ := (x + 2 * Real.cos α) / Real.sin α

noncomputable def tScale (C : Ctx A α) (p : PDg A) : ℝ := A.ev p.lam * Real.sin α
noncomputable def pO (p : PDg A) : Plane := pt (A.ev p.ox / 4) (A.ev p.oy / 4)

/-- the piece as a framed trapezoid with the fixed model `(cMod, bMod, 1)` and scale `tScale` -/
noncomputable def Pset (C : Ctx A α) (p : PDg A) : Set Plane :=
  frImg (pO p) (uR α p.d) (vR α p.d) (trapCoords (cMod α) (tScale C p * bMod α (A.ev C.xE)) (tScale C p * 1))

theorem corner_inner (C : Ctx A α) (p : PDg A) (m : A.S × A.S) :
    ⟪pt (A.ev m.1) (A.ev m.2), pO p⟫ = A.ev (dotA A m (vtx C p 0)) / 4 ∧
    ⟪pt (A.ev m.1) (A.ev m.2), pO p + (tScale C p * bMod α (A.ev C.xE)) • uR α p.d⟫ = A.ev (dotA A m (vtx C p 1)) / 4 ∧
    ⟪pt (A.ev m.1) (A.ev m.2), pO p + (tScale C p * bMod α (A.ev C.xE) - (tScale C p * 1) * cMod α) • uR α p.d
      + (tScale C p * 1) • vR α p.d⟫ = A.ev (dotA A m (vtx C p 2)) / 4 ∧
    ⟪pt (A.ev m.1) (A.ev m.2), pO p + ((tScale C p * 1) * cMod α) • uR α p.d + (tScale C p * 1) • vR α p.d⟫
      = A.ev (dotA A m (vtx C p 3)) / 4 := by
  have hs := C.sin_pos
  have hs' : Real.sin α ≠ 0 := hs.ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pO, tScale, bMod, cMod, uR, vR,
      dotA, vtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, A.ev_add, A.ev_mul, A.ev_sub,
      A.ev_ofInt, ev_Xd, ev_Yd, C.ev_t, C.ev_s]
    push_cast
    field_simp
    try ring

end Erdos634.Draft.Wk72
