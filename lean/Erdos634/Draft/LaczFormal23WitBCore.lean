-- Draft/LaczFormal23WitBCore.lean -- reflection core for the 74-triangle witness of Laczkovich (1990), Thm 23, triple (pi/8, pi/4, 5pi/8).
-- Coordinates live in Q(sqrt 2), represented exactly as pairs of rationals (`Q2`); a Bool checker (kernel-evaluated in `LaczFormal23WitB`)
-- verifies separating lines, vertex containment, side-length ratios and the area sum; this file proves the checker SOUND.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Combinatorica 10 (1990), Sect. 5, Figs 9-12), Beeson-Zhang.
import Mathlib
import Erdos634.Draft.LaczFormal23WitA

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom MeasureTheory
open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L23WitA

namespace Erdos634.Laczkovich.L23WitBCore

/-! ## The field Q(sqrt 2) as pairs of rationals -/

@[ext] structure Q2 where
  a : ℚ
  b : ℚ
deriving DecidableEq

namespace Q2
def add (p q : Q2) : Q2 := ⟨p.a + q.a, p.b + q.b⟩
def neg (p : Q2) : Q2 := ⟨-p.a, -p.b⟩
def sub (p q : Q2) : Q2 := ⟨p.a - q.a, p.b - q.b⟩
def mul (p q : Q2) : Q2 := ⟨p.a * q.a + 2 * (p.b * q.b), p.a * q.b + p.b * q.a⟩
def ofQ (r : ℚ) : Q2 := ⟨r, 0⟩
instance : Add Q2 := ⟨add⟩
instance : Neg Q2 := ⟨neg⟩
instance : Sub Q2 := ⟨sub⟩
instance : Mul Q2 := ⟨mul⟩

noncomputable def toR (q : Q2) : ℝ := (q.a : ℝ) + (q.b : ℝ) * Real.sqrt 2

theorem hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

@[simp] theorem toR_add (p q : Q2) : toR (p + q) = toR p + toR q := by
  show toR (add p q) = _; simp only [toR, add]; push_cast; ring
@[simp] theorem toR_neg (p : Q2) : toR (-p) = - toR p := by
  show toR (neg p) = _; simp only [toR, neg]; push_cast; ring
@[simp] theorem toR_sub (p q : Q2) : toR (p - q) = toR p - toR q := by
  show toR (sub p q) = _; simp only [toR, sub]; push_cast; ring
@[simp] theorem toR_mul (p q : Q2) : toR (p * q) = toR p * toR q := by
  show toR (mul p q) = _; simp only [toR, mul]; push_cast
  linear_combination (-((p.b : ℝ) * (q.b : ℝ))) * hr
@[simp] theorem toR_ofQ (r : ℚ) : toR (ofQ r) = (r : ℝ) := by simp [toR, ofQ]

theorem toR_inj {p q : Q2} (h : toR p = toR q) : p = q := by
  have hirr := irrational_sqrt_two
  unfold toR at h
  have hb : (p.b : ℝ) = q.b := by
    by_contra hne
    have hne' : (p.b : ℝ) - q.b ≠ 0 := sub_ne_zero.mpr hne
    apply hirr
    refine ⟨((q.a - p.a) / (p.b - q.b) : ℚ), ?_⟩
    push_cast
    field_simp
    linarith
  have hb' : p.b = q.b := by exact_mod_cast hb
  have ha : (p.a : ℝ) = q.a := by rw [hb'] at h; linarith
  have ha' : p.a = q.a := by exact_mod_cast ha
  ext <;> assumption

theorem toR_ne {p q : Q2} (h : p ≠ q) : toR p ≠ toR q := fun e => h (toR_inj e)

/-- `p <= 0` in Q(sqrt 2), decided on the rational pair. -/
def le0 (q : Q2) : Bool :=
  decide (q.a ≤ 0 ∧ q.b ≤ 0) || decide (q.a ≤ 0 ∧ 0 < q.b ∧ 2 * (q.b * q.b) ≤ q.a * q.a) ||
    decide (0 < q.a ∧ q.b < 0 ∧ q.a * q.a ≤ 2 * (q.b * q.b))

theorem le0_sound {q : Q2} (h : le0 q = true) : toR q ≤ 0 := by
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 := hr
  unfold le0 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  unfold toR
  rcases h with (⟨h1, h2'⟩ | ⟨h1, h2', h3⟩) | ⟨h1, h2', h3⟩
  · have a1 : (q.a : ℝ) ≤ 0 := by exact_mod_cast h1
    have b1 : (q.b : ℝ) ≤ 0 := by exact_mod_cast h2'
    nlinarith
  · have a1 : (q.a : ℝ) ≤ 0 := by exact_mod_cast h1
    have b1 : (0 : ℝ) < q.b := by exact_mod_cast h2'
    have c1 : 2 * ((q.b : ℝ) * q.b) ≤ (q.a : ℝ) * q.a := by exact_mod_cast h3
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos b1 hp]
  · have a1 : (0 : ℝ) < q.a := by exact_mod_cast h1
    have b1 : (q.b : ℝ) < 0 := by exact_mod_cast h2'
    have c1 : (q.a : ℝ) * q.a ≤ 2 * ((q.b : ℝ) * q.b) := by exact_mod_cast h3
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos (neg_pos.mpr b1) hp]

end Q2

open Q2

/-! ## Tiles -/

structure Tile where
  x0 : Q2
  y0 : Q2
  x1 : Q2
  y1 : Q2
  x2 : Q2
  y2 : Q2
  s : Q2
  c : Fin 6

def Tile.vx (t : Tile) (k : Fin 3) : Q2 := ![t.x0, t.x1, t.x2] k
def Tile.vy (t : Tile) (k : Fin 3) : Q2 := ![t.y0, t.y1, t.y2] k

def zero : Q2 := ⟨0, 0⟩
@[simp] theorem toR_zero : toR zero = 0 := by simp [zero, toR]

def Tile.det (t : Tile) : Q2 := (t.x1 - t.x0) * (t.y2 - t.y0) - (t.x2 - t.x0) * (t.y1 - t.y0)

theorem toR_det (t : Tile) : toR t.det = det3 (toR t.x0) (toR t.y0) (toR t.x1) (toR t.y1) (toR t.x2) (toR t.y2) := by
  simp [Tile.det, det3]

def Tile.sq (t : Tile) (k : Fin 3) : Q2 :=
  ![(t.x1 - t.x2) * (t.x1 - t.x2) + (t.y1 - t.y2) * (t.y1 - t.y2),
    (t.x2 - t.x0) * (t.x2 - t.x0) + (t.y2 - t.y0) * (t.y2 - t.y0),
    (t.x0 - t.x1) * (t.x0 - t.x1) + (t.y0 - t.y1) * (t.y0 - t.y1)] k

/-- squared sines of pi/8, pi/4, 5pi/8 -/
def Pq (j : Fin 3) : Q2 := ![⟨1/2, -1/4⟩, ⟨1/2, 0⟩, ⟨1/2, 1/4⟩] j

def perms : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]
def permsInv : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]

def permOf (c : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := perms c
  invFun := perms (permsInv c)
  left_inv := by revert c; decide
  right_inv := by revert c; decide

theorem permOf_apply (c : Fin 6) (k : Fin 3) : permOf c k = perms c k := rfl

/-- tile-local checks: nondegenerate, oriented, inside `[0,L]^2`, side-square ratios -/
def Tile.ok (t : Tile) (L : Q2) : Prop :=
  t.det ≠ zero ∧ (le0 t.det = true ∨ le0 (-t.det) = true) ∧
  (∀ k : Fin 3, le0 (-(t.vx k)) = true ∧ le0 (t.vx k - L) = true ∧ le0 (-(t.vy k)) = true ∧ le0 (t.vy k - L) = true) ∧
  t.s ≠ zero ∧ le0 (-t.s) = true ∧ (∀ k : Fin 3, t.sq k = t.s * Pq (perms t.c k))

instance (t : Tile) (L : Q2) : Decidable (t.ok L) := by unfold Tile.ok; infer_instance

def Tile.absDet (t : Tile) : Q2 := if le0 t.det then -t.det else t.det

/-- directed line through `P`, `Q`: the value at `v` -/
def lineV (px py qx qy vx vy : Q2) : Q2 := (qx - px) * (vy - py) - (vx - px) * (qy - py)

def sepOne (t u : Tile) (l : Q2 × Q2 × Q2 × Q2) : Bool :=
  (decide (l.1 ≠ l.2.2.1) || decide (l.2.1 ≠ l.2.2.2)) &&
  (le0 (lineV l.1 l.2.1 l.2.2.1 l.2.2.2 t.x0 t.y0) && le0 (lineV l.1 l.2.1 l.2.2.1 l.2.2.2 t.x1 t.y1) &&
    le0 (lineV l.1 l.2.1 l.2.2.1 l.2.2.2 t.x2 t.y2)) &&
  (le0 (-(lineV l.1 l.2.1 l.2.2.1 l.2.2.2 u.x0 u.y0)) && le0 (-(lineV l.1 l.2.1 l.2.2.1 l.2.2.2 u.x1 u.y1)) &&
    le0 (-(lineV l.1 l.2.1 l.2.2.1 l.2.2.2 u.x2 u.y2)))

def Tile.lines (t : Tile) : List (Q2 × Q2 × Q2 × Q2) :=
  [(t.x0, t.y0, t.x1, t.y1), (t.x1, t.y1, t.x0, t.y0), (t.x1, t.y1, t.x2, t.y2), (t.x2, t.y2, t.x1, t.y1),
   (t.x2, t.y2, t.x0, t.y0), (t.x0, t.y0, t.x2, t.y2)]

def sepTU (t u : Tile) : Bool := (t.lines ++ u.lines).any (sepOne t u)

/-! ## Soundness -/

theorem det_ne {t : Tile} {L : Q2} (h : t.ok L) :
    det3 (toR t.x0) (toR t.y0) (toR t.x1) (toR t.y1) (toR t.x2) (toR t.y2) ≠ 0 := by
  have := toR_ne h.1
  rw [← toR_det]; simpa using this

theorem pt_mem {t : Tile} {L : Q2} (h : t.ok L) (k : Fin 3) :
    mkPt (toR (t.vx k)) (toR (t.vy k)) ∈ Rect (toR L) (toR L) := by
  obtain ⟨a0, a1, a2, a3⟩ := h.2.2.1 k
  have b0 := le0_sound a0; have b1 := le0_sound a1; have b2 := le0_sound a2; have b3 := le0_sound a3
  simp only [toR_neg, toR_sub] at b0 b1 b2 b3
  exact mem_Rect_mk _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)


theorem absDet_sound {t : Tile} {L : Q2} (h : t.ok L) :
    |det3 (toR t.x0) (toR t.y0) (toR t.x1) (toR t.y1) (toR t.x2) (toR t.y2)| = toR t.absDet := by
  rw [← toR_det]
  unfold Tile.absDet
  split_ifs with hl
  · have := le0_sound hl
    rw [abs_of_nonpos this, toR_neg]
  · have h' : le0 (-t.det) = true := by
      rcases h.2.1 with h1 | h1
      · exact absurd h1 hl
      · exact h1
    have := le0_sound h'
    rw [toR_neg] at this
    rw [abs_of_nonneg (by linarith)]

theorem sepOne_sound {t u : Tile} {l : Q2 × Q2 × Q2 × Q2} (h : sepOne t u l = true) (T U : Tri)
    (hT : ∀ k, T.pts k = mkPt (toR (t.vx k)) (toR (t.vy k)))
    (hU : ∀ k, U.pts k = mkPt (toR (u.vx k)) (toR (u.vy k))) :
    Disjoint (interior T.carrier) (interior U.carrier) := by
  unfold sepOne at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hne, ⟨⟨h0, h1⟩, h2⟩⟩, ⟨⟨g0, g1⟩, g2⟩⟩ := h
  have hne' : toR l.1 ≠ toR l.2.2.1 ∨ toR l.2.1 ≠ toR l.2.2.2 := by
    rcases hne with h | h
    · exact Or.inl (toR_ne h)
    · exact Or.inr (toR_ne h)
  have hg : ∀ k : Fin 3, le0 (-(lineV l.1 l.2.1 l.2.2.1 l.2.2.2 (u.vx k) (u.vy k))) = true := by
    intro k
    match k with
    | ⟨0, _⟩ => exact g0
    | ⟨1, _⟩ => exact g1
    | ⟨2, _⟩ => exact g2
  have ev : ∀ (V : Tile) (k : Fin 3), lineFun (toR l.1) (toR l.2.1) (toR l.2.2.1) (toR l.2.2.2)
      (mkPt (toR (V.vx k)) (toR (V.vy k))) = toR (lineV l.1 l.2.1 l.2.2.1 l.2.2.2 (V.vx k) (V.vy k)) := by
    intro V k
    simp only [lineFun_apply, mkPt_zero, mkPt_one, lineV, toR_sub, toR_mul]
  refine disj_of_line T U (toR l.1) (toR l.2.1) (toR l.2.2.1) (toR l.2.2.2) hne' ?_ ?_
  · intro k
    rw [hT k, ev]
    apply le0_sound
    fin_cases k
    exacts [h0, h1, h2]
  · intro k
    rw [hU k, ev]
    have := le0_sound (hg k)
    rw [toR_neg] at this
    linarith

theorem sepTU_sound {t u : Tile} (h : sepTU t u = true) (T U : Tri)
    (hT : ∀ k, T.pts k = mkPt (toR (t.vx k)) (toR (t.vy k)))
    (hU : ∀ k, U.pts k = mkPt (toR (u.vx k)) (toR (u.vy k))) :
    Disjoint (interior T.carrier) (interior U.carrier) := by
  unfold sepTU at h
  rw [List.any_eq_true] at h
  obtain ⟨l, _, hl⟩ := h
  exact sepOne_sound hl T U hT hU

/-! ## Angles from squared sides -/

noncomputable def M : Fin 3 → ℝ := ![Real.pi / 8, Real.pi / 4, 5 * Real.pi / 8]

theorem M_pos (j : Fin 3) : 0 < M j := by
  have := Real.pi_pos
  fin_cases j <;> simp [M] <;> positivity
theorem M_lt (j : Fin 3) : M j < Real.pi := by
  have := Real.pi_pos
  fin_cases j <;> simp [M] <;> linarith
theorem M_sum : M 0 + M 1 + M 2 = Real.pi := by
  simp [M]; ring

theorem cos_eight_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]; norm_num

theorem sinsq (j : Fin 3) : Real.sin (M j) ^ 2 = toR (Pq j) := by
  have h2 := hr
  fin_cases j
  · have e0 : M 0 = Real.pi / 8 := by simp [M]
    have p0 : toR (Pq 0) = 1 / 2 - Real.sqrt 2 / 4 := by
      show toR ⟨1/2, -1/4⟩ = _; unfold toR; push_cast; ring
    show Real.sin (M 0) ^ 2 = toR (Pq 0)
    rw [e0, p0]
    have := Real.sin_sq_add_cos_sq (Real.pi / 8)
    have := cos_eight_sq
    linarith
  · have e0 : M 1 = Real.pi / 4 := by simp [M]
    have p0 : toR (Pq 1) = 1 / 2 := by
      show toR ⟨1/2, 0⟩ = _; unfold toR; push_cast; ring
    show Real.sin (M 1) ^ 2 = toR (Pq 1)
    rw [e0, p0, Real.sin_pi_div_four, div_pow, h2]; norm_num
  · have e0 : M 2 = Real.pi / 8 + Real.pi / 2 := by simp [M]; ring
    have p0 : toR (Pq 2) = 1 / 2 + Real.sqrt 2 / 4 := by
      show toR ⟨1/2, 1/4⟩ = _; unfold toR; push_cast; ring
    show Real.sin (M 2) ^ 2 = toR (Pq 2)
    rw [e0, p0, Real.sin_add_pi_div_two, cos_eight_sq]
    ring

theorem key_sin (α β γ : ℝ) (h : α + β + γ = Real.pi) :
    Real.sin β ^ 2 + Real.sin γ ^ 2 - Real.sin α ^ 2 = 2 * Real.sin β * Real.sin γ * Real.cos α := by
  have hα : α = Real.pi - (β + γ) := by linarith
  subst hα
  rw [Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add, Real.cos_add]
  have hb := Real.sin_sq_add_cos_sq β
  have hg := Real.sin_sq_add_cos_sq γ
  linear_combination (-(Real.sin β) ^ 2) * hg + (-(Real.sin γ) ^ 2) * hb

theorem tile_angles (T : Tri) (σ : Equiv.Perm (Fin 3)) (c : ℝ) (hc : 0 < c)
    (e : ∀ k, T.oppLen k ^ 2 = c ^ 2 * Real.sin (M (σ k)) ^ 2) : ∀ k, T.angleAt k = M (σ k) := by
  have hsum : M (σ 0) + M (σ 1) + M (σ 2) = Real.pi := by
    have := Equiv.sum_comp σ M
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    rw [this]; exact M_sum
  have hs : ∀ k, 0 < Real.sin (M (σ k)) := fun k => Real.sin_pos_of_pos_of_lt_pi (M_pos _) (M_lt _)
  have len : ∀ k, T.oppLen k = c * Real.sin (M (σ k)) := by
    intro k
    refine (sq_eq_sq₀ (Erdos634.Draft.G3CAng.oppLen_pos T k) (by have := hs k; positivity)).mp ?_
    rw [e k]; ring
  obtain ⟨k0, k1, k2⟩ := cos_ang T (c * Real.sin (M (σ 0))) (c * Real.sin (M (σ 1))) (c * Real.sin (M (σ 2)))
    (by have := hs 0; positivity) (by have := hs 1; positivity) (by have := hs 2; positivity) (len 0) (len 1) (len 2)
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  intro k
  fin_cases k
  · show T.angleAt 0 = M (σ 0)
    refine angleAt_of_cos' T 0 _ (M_pos _).le (M_lt _).le ?_
    rw [k0, div_eq_iff (by positivity)]
    linear_combination c ^ 2 * key_sin _ _ _ hsum
  · show T.angleAt 1 = M (σ 1)
    refine angleAt_of_cos' T 1 _ (M_pos _).le (M_lt _).le ?_
    rw [k1, div_eq_iff (by positivity)]
    linear_combination c ^ 2 * key_sin (M (σ 1)) (M (σ 2)) (M (σ 0)) (by linarith)
  · show T.angleAt 2 = M (σ 2)
    refine angleAt_of_cos' T 2 _ (M_pos _).le (M_lt _).le ?_
    rw [k2, div_eq_iff (by positivity)]
    linear_combination c ^ 2 * key_sin (M (σ 2)) (M (σ 0)) (M (σ 1)) (by linarith)

theorem tile_ok_angles {t : Tile} {L : Q2} (h : t.ok L) :
    ∀ k, (mkTri (toR t.x0) (toR t.y0) (toR t.x1) (toR t.y1) (toR t.x2) (toR t.y2) (det_ne h)).angleAt k
      = M (permOf t.c k) := by
  have hs0 : 0 ≤ toR t.s := by
    have := le0_sound h.2.2.2.2.1
    rw [toR_neg] at this; linarith
  have hs1 : toR t.s ≠ 0 := by
    intro e0; apply h.2.2.2.1; apply toR_inj; rw [e0]; simp
  have hspos : 0 < toR t.s := lt_of_le_of_ne hs0 (Ne.symm hs1)
  have hc : 0 < Real.sqrt (toR t.s) := Real.sqrt_pos.mpr hspos
  refine tile_angles _ (permOf t.c) _ hc ?_
  intro k
  rw [Real.sq_sqrt hs0]
  have hk := congrArg toR (h.2.2.2.2.2 k)
  rw [toR_mul] at hk
  rw [permOf_apply]
  have sq : (mkTri (toR t.x0) (toR t.y0) (toR t.x1) (toR t.y1) (toR t.x2) (toR t.y2) (det_ne h)).oppLen k ^ 2
      = toR (t.sq k) := by
    fin_cases k
    · show dist (mkPt (toR t.x1) (toR t.y1)) (mkPt (toR t.x2) (toR t.y2)) ^ 2 = _
      rw [dist_sq_mkPt]; simp [Tile.sq]; ring
    · show dist (mkPt (toR t.x2) (toR t.y2)) (mkPt (toR t.x0) (toR t.y0)) ^ 2 = _
      rw [dist_sq_mkPt]; simp [Tile.sq]; ring
    · show dist (mkPt (toR t.x0) (toR t.y0)) (mkPt (toR t.x1) (toR t.y1)) ^ 2 = _
      rw [dist_sq_mkPt]; simp [Tile.sq]; ring
  rw [sq, hk, sinsq]

/-! ## Area sum -/

def sumAbs {n : ℕ} (D : Fin n → Tile) : Q2 := ⟨∑ i, (D i).absDet.a, ∑ i, (D i).absDet.b⟩

theorem sum_abs_sound {n : ℕ} (D : Fin n → Tile) (L : Q2) (h : ∀ i, (D i).ok L) :
    ∑ i, |det3 (toR (D i).x0) (toR (D i).y0) (toR (D i).x1) (toR (D i).y1) (toR (D i).x2) (toR (D i).y2)|
      = toR (sumAbs D) := by
  rw [Finset.sum_congr rfl (fun i _ => absDet_sound (h i))]
  simp only [toR, sumAbs, Rat.cast_sum, Finset.sum_add_distrib, Finset.sum_mul]

end Erdos634.Laczkovich.L23WitBCore
