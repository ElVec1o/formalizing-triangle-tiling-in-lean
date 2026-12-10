import Mathlib
import Erdos634.Draft.Wk27L12Core
import Erdos634.Draft.Wk49C
import Erdos634.Draft.Wk50G
import Erdos634.Draft.Wk56B
import Erdos634.Draft.Wk51A

/-!
# Wk104A: the pinwheel chain tiles a regular `n`-gon (all `n >= 5`, all real shapes), 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, Discrete Comput. Geom. 19 (1998) 411-425,
proof of Theorem 2 (pp. 413-414): the chain of trapezoids `T_1(x), T_2(x), T_3(x)` rotated about the origin, written out there for `n = 7` (and `n = 8`).
Here the chain has any length and every link has its own shape (the generalisation, the linear recursion and the winding-number proof are ours).

Data: `a b e y : ℕ → ℝ`.  The state `(a_i, b_i, e_i)` starts at `(1, 0, 1)` and `a_{i+1} = y_i + 2 c a_i - e_i`, `b_{i+1} = a_i`, `e_{i+1} = b_i + y_i`,
`c = cos (2π/n)`.  Link `i` is the symmetric trapezoid with leg `a_i`, short base `y_i`, base angle `2π/n`, taken in all `n` rotated positions.
If `a_i > 0`, `y_i > 0` for `i <= K` and `a_{K+1} = 0`, then these `n (K+1)` trapezoids have disjoint interiors and their union is the
regular `n`-gon of apothem `(b_{K+1} + e_{K+1}) sin (2π/n) / (2 (1 - c))` (`chain_tiles`).

Method: for a point `z` off all lines through two vertices, the winding number of the state loop grows at each step by the sum of the winding numbers of the
`n` new trapezoids (collinear splitting only), starts at `0` and ends as the winding number of the regular `n`-gon.
-/

namespace Erdos634.Draft.Wk104

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.LaczFormal.Thm21 (ConvPoly cross2)
open Erdos634.Draft.Wk27L12Core (GenP Lset segment_sub_Lset exists_generic)
open Erdos634.Draft.Wk38 Erdos634.Draft.Wk56

/-! ## unit vectors -/

/-- the unit vector at angle `t` -/
noncomputable def U (t : ℝ) : Plane := pt (Real.cos t) (Real.sin t)

theorem U0 (t : ℝ) : U t 0 = Real.cos t := by simp [U, pt]
theorem U1 (t : ℝ) : U t 1 = Real.sin t := by simp [U, pt]

theorem inner_U (s t : ℝ) : ⟪U s, U t⟫ = Real.cos (s - t) := by
  rw [inner_eq, U0, U0, U1, U1, Real.cos_sub]

theorem norm_U (t : ℝ) : ‖U t‖ = 1 := by
  unfold U
  exact norm_pt_eq_one (by have := Real.sin_sq_add_cos_sq t; linarith)

variable (n : ℕ) [NeZero n]

/-- the angle `2π/n` -/
noncomputable def al : ℝ := 2 * Real.pi / n
/-- `cos (2π/n)` -/
noncomputable def co : ℝ := Real.cos (al n)
/-- `sin (2π/n)` -/
noncomputable def si : ℝ := Real.sin (al n)

/-- direction of the leg of sector `s` -/
noncomputable def Dv (s : Fin n) : Plane := U (s.val * al n + al n - Real.pi / 2)
/-- the normal of `Dv s` to its left -/
noncomputable def Pv (s : Fin n) : Plane := U (s.val * al n + al n)

theorem Dv0 (s : Fin n) : Dv n s 0 = Real.sin (s.val * al n + al n) := by
  rw [Dv, U0, Real.cos_sub_pi_div_two]
theorem Dv1 (s : Fin n) : Dv n s 1 = - Real.cos (s.val * al n + al n) := by
  rw [Dv, U1, Real.sin_sub_pi_div_two]
theorem Pv0 (s : Fin n) : Pv n s 0 = Real.cos (s.val * al n + al n) := by rw [Pv, U0]
theorem Pv1 (s : Fin n) : Pv n s 1 = Real.sin (s.val * al n + al n) := by rw [Pv, U1]

theorem norm_Dv (s : Fin n) : ‖Dv n s‖ = 1 := norm_U _
theorem norm_Pv (s : Fin n) : ‖Pv n s‖ = 1 := norm_U _

theorem inner_DP (s : Fin n) : ⟪Dv n s, Pv n s⟫ = 0 := by
  rw [inner_eq, Dv0, Dv1, Pv0, Pv1]; ring

theorem cross_DP (s : Fin n) : Dv n s 0 * Pv n s 1 - Dv n s 1 * Pv n s 0 = 1 := by
  rw [Dv0, Dv1, Pv0, Pv1]
  have := Real.sin_sq_add_cos_sq (s.val * al n + al n)
  nlinarith

theorem val_succ_angle (s : Fin n) : ∃ k : ℤ, ((s + 1 : Fin n).val : ℝ) * al n = (s.val : ℝ) * al n + al n + k * (2 * Real.pi) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h1 : ((s + 1 : Fin n).val) = (s.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have h2 : (s.val + 1) % n + n * ((s.val + 1) / n) = s.val + 1 := Nat.mod_add_div _ _
  refine ⟨-(((s.val + 1) / n : ℕ) : ℤ), ?_⟩
  have h3 : (((s + 1 : Fin n).val : ℕ) : ℝ) = (s.val : ℝ) + 1 - n * (((s.val + 1) / n : ℕ) : ℝ) := by
    rw [h1]
    have := congrArg (fun m : ℕ => (m : ℝ)) h2
    push_cast at this ⊢
    linarith
  rw [h3, Int.cast_neg, Int.cast_natCast]
  unfold al
  field_simp
  ring

theorem Dv_succ (s : Fin n) : Dv n (s + 1) = co n • Dv n s + si n • Pv n s := by
  obtain ⟨k, hk⟩ := val_succ_angle n s
  have e : (((s + 1 : Fin n).val : ℝ) * al n + al n) = (s.val * al n + al n) + al n + k * (2 * Real.pi) := by
    rw [hk]; ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Dv0, Pv0, co, si]
    rw [e, Real.sin_add_int_mul_two_pi, Real.sin_add]; ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Dv1, Pv1, co, si]
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_add]; ring

theorem Pv_succ (s : Fin n) : Pv n (s + 1) = (- si n) • Dv n s + co n • Pv n s := by
  obtain ⟨k, hk⟩ := val_succ_angle n s
  have e : (((s + 1 : Fin n).val : ℝ) * al n + al n) = (s.val * al n + al n) + al n + k * (2 * Real.pi) := by
    rw [hk]; ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Dv0, Pv0, co, si]
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_add]; ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Dv1, Pv1, co, si]
    rw [e, Real.sin_add_int_mul_two_pi, Real.sin_add]; ring

/-- the other side direction of sector `s` -/
noncomputable def Bv (s : Fin n) : Plane := (- co n) • Dv n s + si n • Pv n s

theorem co_si : co n ^ 2 + si n ^ 2 = 1 := by
  unfold co si
  have := Real.sin_sq_add_cos_sq (al n); linarith

theorem Bv_succ (s : Fin n) : Bv n (s + 1) = - Dv n s := by
  have h := co_si n
  unfold Bv
  rw [Dv_succ, Pv_succ]
  match_scalars
  · linear_combination (-1 : ℝ) * h
  · ring

/-! ## the vertices of the state loop -/

variable (a b e y : ℕ → ℝ)

/-- the notch vertices, as frame coefficients `(p, q)` in sector `s`: `N_i s = p_i (Dv s) + q_i (Pv s)` -/
noncomputable def Nco : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | i + 1 =>
    -- `N_{i+1} = V2_i = N_i + a_i D + b_i B`
    ((Nco i).1 + a i - b i * co n, (Nco i).2 + b i * si n)

noncomputable def Nv (i : ℕ) (s : Fin n) : Plane := (Nco n a b i).1 • Dv n s + (Nco n a b i).2 • Pv n s
noncomputable def V1 (i : ℕ) (s : Fin n) : Plane := Nv n a b i s + a i • Dv n s
noncomputable def V2 (i : ℕ) (s : Fin n) : Plane := V1 n a b i s + b i • Bv n s

theorem Nv_zero (s : Fin n) : Nv n a b 0 s = 0 := by simp [Nv, Nco]

theorem Nv_step (i : ℕ) (s : Fin n) : Nv n a b (i + 1) s = V2 n a b i s := by
  unfold V2 V1 Nv Bv
  simp only [Nco]
  module

structure Chain (K : ℕ) : Prop where
  a0 : a 0 = 1
  b0 : b 0 = 0
  e0 : e 0 = 1
  ra : ∀ i, i ≤ K → a (i + 1) = y i + 2 * co n * a i - e i
  rb : ∀ i, i ≤ K → b (i + 1) = a i
  re : ∀ i, i ≤ K → e (i + 1) = b i + y i
  apos : ∀ i, i ≤ K → 0 < a i
  ypos : ∀ i, i ≤ K → 0 < y i
  close : a (K + 1) = 0

variable {a b e y} {K : ℕ}

/-- the third invariant: `N_i (s+1) = V2_i s - e_i D s` -/
theorem inv3 (H : Chain n a b e y K) : ∀ i, i ≤ K + 1 → ∀ s : Fin n, Nv n a b i (s + 1) = V2 n a b i s - e i • Dv n s := by
  intro i
  induction i with
  | zero =>
    intro _ s
    simp only [V2, V1, Nv_zero, H.a0, H.b0, H.e0]
    module
  | succ i ih =>
    intro hi s
    have hiK : i ≤ K := by omega
    have IH := ih (by omega)
    have hcs := co_si n
    rw [Nv_step]
    have e1 : V2 n a b i (s + 1) = Nv n a b i (s + 1) + a i • Dv n (s + 1) + b i • Bv n (s + 1) := rfl
    have e2 : V2 n a b (i + 1) s = V2 n a b i s + a (i + 1) • Dv n s + b (i + 1) • Bv n s := by
      show Nv n a b (i + 1) s + a (i + 1) • Dv n s + b (i + 1) • Bv n s = _
      rw [Nv_step]
    rw [e1, e2, Bv_succ, Dv_succ, IH s, H.ra i hiK, H.rb i hiK, H.re i hiK]
    unfold Bv
    module

/-! ## the trapezoids -/

/-- the four corners of link `i` in sector `s`, counterclockwise -/
noncomputable def quad (i : ℕ) (s : Fin n) : Fin 4 → Plane :=
  ![Nv n a b i (s + 1), V1 n a b (i + 1) s, V2 n a b (i + 1) s, V1 n a b i (s + 1)]

/-- link `i` in sector `s`, as a filled symmetric trapezoid -/
noncomputable def piece (a b y : ℕ → ℝ) (i : ℕ) (s : Fin n) : Set Plane :=
  frImg (Nv n a b i (s + 1)) (Dv n s) (Pv n s) (trapCoords (co n / si n) (y i + 2 * co n * a i) (a i * si n))

/-- corner formulas in the frame at `N_i (s+1)` -/
theorem quad_frame (H : Chain n a b e y K) (i : ℕ) (hi : i ≤ K) (s : Fin n) :
    quad n (a := a) (b := b) i s 0 = Nv n a b i (s + 1) ∧
    quad n (a := a) (b := b) i s 1 = Nv n a b i (s + 1) + (y i + 2 * co n * a i) • Dv n s ∧
    quad n (a := a) (b := b) i s 2 = Nv n a b i (s + 1) + (y i + a i * co n) • Dv n s + (a i * si n) • Pv n s ∧
    quad n (a := a) (b := b) i s 3 = Nv n a b i (s + 1) + (a i * co n) • Dv n s + (a i * si n) • Pv n s := by
  have h3 := inv3 n H i (by omega) s
  have hV1 : V1 n a b (i + 1) s = Nv n a b i (s + 1) + (y i + 2 * co n * a i) • Dv n s := by
    have : V1 n a b (i + 1) s = V2 n a b i s + a (i + 1) • Dv n s := by
      show Nv n a b (i + 1) s + a (i + 1) • Dv n s = _
      rw [Nv_step]
    rw [this, h3, H.ra i hi]; module
  refine ⟨rfl, hV1, ?_, ?_⟩
  · show V1 n a b (i + 1) s + b (i + 1) • Bv n s = _
    rw [hV1, H.rb i hi]; unfold Bv; module
  · show Nv n a b i (s + 1) + a i • Dv n (s + 1) = _
    rw [Dv_succ]; module

/-! ## winding numbers -/

/-- the angle step -/
noncomputable abbrev S (z p q : Plane) : ℝ := Erdos634.Draft.Wk51.SP z p q

theorem tri_line {z p d p1 p2 p3 : Plane} (r s t : ℝ) (e1 : p1 = p + r • d) (e2 : p2 = p + s • d) (e3 : p3 = p + t • d)
    (h12 : z ∉ segment ℝ p1 p2) (h23 : z ∉ segment ℝ p2 p3) (h31 : z ∉ segment ℝ p3 p1) :
    S z p1 p2 + S z p2 p3 = S z p1 p3 := by
  have hb : p2 ∈ segment ℝ p1 p3 ∨ p1 ∈ segment ℝ p3 p2 ∨ p3 ∈ segment ℝ p2 p1 := by
    subst e1 e2 e3
    have key : ∀ r s t : ℝ, (r ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ r) → p + s • d ∈ segment ℝ (p + r • d) (p + t • d) :=
      fun r s t h => Erdos634.Draft.Wk51.line_mem p d h
    rcases le_total r s with h1 | h1 <;> rcases le_total s t with h2 | h2 <;> rcases le_total r t with h3 | h3
    all_goals first
      | exact Or.inl (key r s t (Or.inl ⟨by linarith, by linarith⟩))
      | exact Or.inl (key r s t (Or.inr ⟨by linarith, by linarith⟩))
      | exact Or.inr (Or.inl (key t r s (Or.inl ⟨by linarith, by linarith⟩)))
      | exact Or.inr (Or.inl (key t r s (Or.inr ⟨by linarith, by linarith⟩)))
      | exact Or.inr (Or.inr (key s t r (Or.inl ⟨by linarith, by linarith⟩)))
      | exact Or.inr (Or.inr (key s t r (Or.inr ⟨by linarith, by linarith⟩)))
  have h := Erdos634.Draft.Wk51.SP_tri hb h12 h23 h31
  have h31' : z ∉ segment ℝ p1 p3 := by rwa [segment_symm]
  have := Erdos634.Draft.Wk51.SP_antisymm h31'
  show Erdos634.Draft.Wk51.SP z p1 p2 + Erdos634.Draft.Wk51.SP z p2 p3 = Erdos634.Draft.Wk51.SP z p1 p3
  linarith

theorem sum_shift (f : Fin n → ℝ) : ∑ s : Fin n, f (s + 1) = ∑ s : Fin n, f s :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f

/-- the state loop, as a sum of angle steps -/
noncomputable def Lam (a b : ℕ → ℝ) (i : ℕ) (z : Plane) : ℝ :=
  ∑ s : Fin n, (S z (Nv n a b i s) (V1 n a b i s) + S z (V1 n a b i s) (V2 n a b i s) + S z (V2 n a b i s) (Nv n a b i (s + 1)))

/-- the boundary of link `i` in sector `s` -/
noncomputable def Qs (a b : ℕ → ℝ) (i : ℕ) (s : Fin n) (z : Plane) : ℝ :=
  S z (Nv n a b i (s + 1)) (V1 n a b (i + 1) s) + S z (V1 n a b (i + 1) s) (V2 n a b (i + 1) s)
    + S z (V2 n a b (i + 1) s) (V1 n a b i (s + 1)) + S z (V1 n a b i (s + 1)) (Nv n a b i (s + 1))

/-- the set of all vertices used -/
noncomputable def verts (a b : ℕ → ℝ) (K : ℕ) : Finset Plane :=
  (Finset.range (K + 2) ×ˢ (Finset.univ : Finset (Fin n))).image (fun p => Nv n a b p.1 p.2) ∪
  (Finset.range (K + 2) ×ˢ (Finset.univ : Finset (Fin n))).image (fun p => V1 n a b p.1 p.2) ∪
  (Finset.range (K + 2) ×ˢ (Finset.univ : Finset (Fin n))).image (fun p => V2 n a b p.1 p.2)

theorem mem_N {i : ℕ} (hi : i ≤ K + 1) (s : Fin n) : Nv n a b i s ∈ verts n a b K := by
  unfold verts
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, s), ?_, rfl⟩))
  simp; omega
theorem mem_V1 {i : ℕ} (hi : i ≤ K + 1) (s : Fin n) : V1 n a b i s ∈ verts n a b K := by
  unfold verts
  refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, s), ?_, rfl⟩))
  simp; omega
theorem mem_V2 {i : ℕ} (hi : i ≤ K + 1) (s : Fin n) : V2 n a b i s ∈ verts n a b K := by
  unfold verts
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, s), ?_, rfl⟩)
  simp; omega

theorem gen_seg {T : Finset Plane} {z p q : Plane} (hz : GenP T z) (hp : p ∈ T) (hq : q ∈ T) : z ∉ segment ℝ p q :=
  fun h => hz p hp q hq (segment_sub_Lset _ _ h)

theorem Lam_step (H : Chain n a b e y K) {z : Plane} (hz : GenP (verts n a b K) z) (i : ℕ) (hi : i ≤ K) :
    Lam n a b (i + 1) z = Lam n a b i z + ∑ s : Fin n, Qs n a b i s z := by
  have hi1 : i + 1 ≤ K + 1 := by omega
  have hi0 : i ≤ K + 1 := by omega
  have sg : ∀ p ∈ verts n a b K, ∀ q ∈ verts n a b K, z ∉ segment ℝ p q := fun p hp q hq => gen_seg hz hp hq
  -- the two collinear splits, sector by sector
  have split1 : ∀ s : Fin n, S z (V2 n a b i s) (Nv n a b i (s + 1)) + S z (Nv n a b i (s + 1)) (V1 n a b (i + 1) s)
      = S z (V2 n a b i s) (V1 n a b (i + 1) s) := by
    intro s
    obtain ⟨-, h1, -, -⟩ := quad_frame n H i hi s
    have h1' : V1 n a b (i + 1) s = Nv n a b i (s + 1) + (y i + 2 * co n * a i) • Dv n s := h1
    have h3 := inv3 n H i hi0 s
    refine tri_line (p := Nv n a b i (s + 1)) (d := Dv n s) (e i) 0 (y i + 2 * co n * a i) ?_ ?_ h1' ?_ ?_ ?_
    · rw [h3]; module
    · module
    · exact sg _ (mem_V2 n hi0 s) _ (mem_N n hi0 _)
    · exact sg _ (mem_N n hi0 _) _ (mem_V1 n hi1 s)
    · exact sg _ (mem_V1 n hi1 s) _ (mem_V2 n hi0 s)
  have split2 : ∀ s : Fin n, S z (V2 n a b (i + 1) s) (V1 n a b i (s + 1)) + S z (V1 n a b i (s + 1)) (V2 n a b i (s + 1))
      = S z (V2 n a b (i + 1) s) (V2 n a b i (s + 1)) := by
    intro s
    obtain ⟨-, -, h2, h3⟩ := quad_frame n H i hi s
    have h2' : V2 n a b (i + 1) s = Nv n a b i (s + 1) + (y i + a i * co n) • Dv n s + (a i * si n) • Pv n s := h2
    have h3' : V1 n a b i (s + 1) = Nv n a b i (s + 1) + (a i * co n) • Dv n s + (a i * si n) • Pv n s := h3
    refine tri_line (p := V1 n a b i (s + 1)) (d := Dv n s) (y i) 0 (- b i) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h2', h3']; module
    · module
    · show V1 n a b i (s + 1) + b i • Bv n (s + 1) = _
      rw [Bv_succ]; module
    · exact sg _ (mem_V2 n hi1 s) _ (mem_V1 n hi0 _)
    · exact sg _ (mem_V1 n hi0 _) _ (mem_V2 n hi0 _)
    · exact sg _ (mem_V2 n hi0 _) _ (mem_V2 n hi1 s)
  have cancel : ∀ s : Fin n, S z (V1 n a b i s) (Nv n a b i s) + S z (Nv n a b i s) (V1 n a b i s) = 0 := fun s =>
    Erdos634.Draft.Wk51.SP_antisymm (sg _ (mem_V1 n hi0 s) _ (mem_N n hi0 s))
  have L1 : Lam n a b (i + 1) z = ∑ s : Fin n, (S z (V2 n a b i s) (V1 n a b (i + 1) s)
      + S z (V1 n a b (i + 1) s) (V2 n a b (i + 1) s) + S z (V2 n a b (i + 1) s) (V2 n a b i (s + 1))) := by
    unfold Lam
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Nv_step, Nv_step]
  rw [L1]
  have E : ∀ s : Fin n, S z (V2 n a b i s) (V1 n a b (i + 1) s)
      + S z (V1 n a b (i + 1) s) (V2 n a b (i + 1) s) + S z (V2 n a b (i + 1) s) (V2 n a b i (s + 1))
      = (S z (V2 n a b i s) (Nv n a b i (s + 1))) + Qs n a b i s z
        + (S z (V1 n a b i (s + 1)) (V2 n a b i (s + 1)))
        + (S z (V1 n a b i (s + 1)) (Nv n a b i (s + 1)) * 0
          - S z (V1 n a b i (s + 1)) (Nv n a b i (s + 1))) := by
    intro s
    rw [← split1 s, ← split2 s]
    unfold Qs
    ring
  rw [Finset.sum_congr rfl (fun s _ => E s)]
  have hc : ∑ s : Fin n, S z (V1 n a b i (s + 1)) (Nv n a b i (s + 1))
      = - ∑ s : Fin n, S z (Nv n a b i s) (V1 n a b i s) := by
    rw [sum_shift n (fun s => S z (V1 n a b i s) (Nv n a b i s)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    linarith [cancel s]
  have hv : ∑ s : Fin n, S z (V1 n a b i (s + 1)) (V2 n a b i (s + 1))
      = ∑ s : Fin n, S z (V1 n a b i s) (V2 n a b i s) :=
    sum_shift n (fun s => S z (V1 n a b i s) (V2 n a b i s))
  unfold Lam
  simp only [mul_zero, zero_sub, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hc, hv]
  ring

theorem Lam_zero (H : Chain n a b e y K) {z : Plane} (hz : GenP (verts n a b K) z) : Lam n a b 0 z = 0 := by
  unfold Lam
  refine Finset.sum_eq_zero (fun s _ => ?_)
  have sg : ∀ p ∈ verts n a b K, ∀ q ∈ verts n a b K, z ∉ segment ℝ p q := fun p hp q hq => gen_seg hz hp hq
  have h0 : 0 ≤ K + 1 := Nat.zero_le _
  have e1 : V2 n a b 0 s = V1 n a b 0 s := by simp [V2, H.b0]
  have e2 : Nv n a b 0 (s + 1) = Nv n a b 0 s := by rw [Nv_zero, Nv_zero]
  rw [e1, e2]
  have h1 := Erdos634.Draft.Wk51.SP_self (sg _ (mem_V1 n h0 s) _ (mem_V1 n h0 s))
  have h2 := Erdos634.Draft.Wk51.SP_antisymm (sg _ (mem_N n h0 s) _ (mem_V1 n h0 s))
  show Erdos634.Draft.Wk51.SP z _ _ + Erdos634.Draft.Wk51.SP z _ _ + Erdos634.Draft.Wk51.SP z _ _ = 0
  linarith

theorem Lam_sum (H : Chain n a b e y K) {z : Plane} (hz : GenP (verts n a b K) z) :
    ∀ m, m ≤ K + 1 → Lam n a b m z = ∑ i ∈ Finset.range m, ∑ s : Fin n, Qs n a b i s z := by
  intro m
  induction m with
  | zero => intro _; simp [Lam_zero n H hz]
  | succ m ih =>
    intro hm
    rw [Lam_step n H hz m (by omega), ih (by omega), Finset.sum_range_succ]

theorem windP_quad (i : ℕ) (s : Fin n) (z : Plane) : 2 * Real.pi * windP (quad n (a := a) (b := b) i s) z = Qs n a b i s z := by
  rw [Erdos634.Draft.Wk51.windP_eq_SP, Fin.sum_univ_four]
  rfl

/-- the final polygon -/
noncomputable def Vf (a b : ℕ → ℝ) (K : ℕ) (s : Fin n) : Plane := V2 n a b (K + 1) s

theorem windP_final (H : Chain n a b e y K) {z : Plane} (hz : GenP (verts n a b K) z) :
    2 * Real.pi * windP (Vf n a b K) z = Lam n a b (K + 1) z := by
  have sg : ∀ p ∈ verts n a b K, ∀ q ∈ verts n a b K, z ∉ segment ℝ p q := fun p hp q hq => gen_seg hz hp hq
  have hK : K + 1 ≤ K + 1 := le_refl _
  rw [Erdos634.Draft.Wk51.windP_eq_SP]
  have e1 : ∀ s : Fin n, V1 n a b (K + 1) s = Nv n a b (K + 1) s := by
    intro s; simp [V1, H.close]
  have split : ∀ s : Fin n, S z (Vf n a b K s) (Nv n a b (K + 1) (s + 1)) + S z (Nv n a b (K + 1) (s + 1)) (Vf n a b K (s + 1))
      = S z (Vf n a b K s) (Vf n a b K (s + 1)) := by
    intro s
    have h3 := inv3 n H (K + 1) hK s
    refine tri_line (p := Nv n a b (K + 1) (s + 1)) (d := Dv n s) (e (K + 1)) 0 (- b (K + 1)) ?_ ?_ ?_ ?_ ?_ ?_
    · unfold Vf; rw [h3]; module
    · module
    · unfold Vf V2
      rw [e1, Bv_succ]; module
    · exact sg _ (mem_V2 n hK s) _ (mem_N n hK _)
    · exact sg _ (mem_N n hK _) _ (mem_V2 n hK _)
    · exact sg _ (mem_V2 n hK _) _ (mem_V2 n hK _)
  have hself : ∀ s : Fin n, S z (Nv n a b (K + 1) s) (Nv n a b (K + 1) s) = 0 := fun s =>
    Erdos634.Draft.Wk51.SP_self (sg _ (mem_N n hK s) _ (mem_N n hK s))
  unfold Lam
  have E : ∀ s : Fin n, S z (Nv n a b (K + 1) s) (V1 n a b (K + 1) s) + S z (V1 n a b (K + 1) s) (V2 n a b (K + 1) s)
      + S z (V2 n a b (K + 1) s) (Nv n a b (K + 1) (s + 1))
      = S z (Nv n a b (K + 1) s) (Vf n a b K s) + S z (Vf n a b K s) (Nv n a b (K + 1) (s + 1)) := by
    intro s
    rw [e1, hself, zero_add]
    rfl
  rw [Finset.sum_congr rfl (fun s _ => E s), Finset.sum_add_distrib]
  have hv : ∑ s : Fin n, S z (Nv n a b (K + 1) s) (Vf n a b K s)
      = ∑ s : Fin n, S z (Nv n a b (K + 1) (s + 1)) (Vf n a b K (s + 1)) :=
    (sum_shift n (fun s => S z (Nv n a b (K + 1) s) (Vf n a b K s))).symm
  rw [hv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have := split s
  show Erdos634.Draft.Wk51.SP z _ _ = _
  show S z (Vf n a b K s) (Vf n a b K (s + 1)) = _
  linarith

/-- the chain identity for winding numbers -/
theorem wind_identity (H : Chain n a b e y K) {z : Plane} (hz : GenP (verts n a b K) z) :
    windP (Vf n a b K) z = ∑ p : Fin (K + 1) × Fin n, windP (quad n (a := a) (b := b) p.1.val p.2) z := by
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  rw [windP_final n H hz, Lam_sum n H hz (K + 1) (le_refl _), Finset.mul_sum, Fintype.sum_prod_type,
    Fin.sum_univ_eq_sum_range (fun i => ∑ s : Fin n, 2 * Real.pi * windP (quad n (a := a) (b := b) i s) z)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun s _ => ?_))
  rw [windP_quad]

end Erdos634.Draft.Wk104
