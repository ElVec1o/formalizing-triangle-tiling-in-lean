import Mathlib
import Erdos634.Draft.LaczFormalThm21vFix
import Erdos634.Draft.LaczFormalRG4AngleSum
import Erdos634.Draft.LaczFormal2B7F

/-!
# DCG 48 (2012), Theorem 2.1 (v), (vi): genuine geometric central symmetry of the target polygon

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Thm 2.1), Beeson, Beeson-Zhang.
`Concl5` / `Concl6` encode "centrally symmetric" as `M = 2k`, side lengths `l_{i+k} = l_i` and all interior angles equal.
Here: `CentrallySymmetric P` (a point `c` with `x ↦ 2c - x` mapping `P.carrier` onto itself), and
* `edges_antipodal_of_equal_angles` : `ConvPoly` with `M = 2k`, all angles equal, `l_{i+k} = l_i`  ==>  `v_{i+k+1} - v_{i+k} = -(v_{i+1} - v_i)`
  (the extra datum, edge DIRECTION, is derived from the angle sum `(M-2)π` and equal exterior angles `π/k`);
* `centrallySymmetric_of_periodic` : the same hypotheses ==> `CentrallySymmetric P`, centre `(v_0 + v_k)/2`;
* `theorem21_unconditional_geometric_v` / `_vi`.
-/

open scoped Classical Fin.NatCast Fin.CommRing
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.CS

/-- The polygon is centrally symmetric: some point reflection maps its carrier onto itself. -/
def CentrallySymmetric {M : ℕ} [NeZero M] (P : ConvPoly M) : Prop :=
  ∃ c : Plane, (fun x : Plane => (2 : ℝ) • c - x) '' P.carrier = P.carrier

section
variable {M : ℕ} [NeZero M] (P : ConvPoly M)

/-- Edge vector. -/
noncomputable def ed (i : Fin M) : Plane := P.v (i + 1) - P.v i

/-- Complex coordinate of a plane vector. -/
noncomputable def zc (u : Plane) : ℂ := ⟨u 0, u 1⟩

theorem norm_zc (u : Plane) : ‖zc u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, norm_sq_plane]
  simp [Complex.normSq_apply, zc]; ring

theorem cross_consec (i : Fin M) : 0 < cross2 (ed P i) (ed P (i + 1)) := by
  have hM := P.three_le
  obtain ⟨h1, h2, h3, -, -, h5⟩ := ConvPoly.fin_facts hM i
  have h := P.left i (i + 2) h2 h3
  rw [← h5] at h
  have : cross2 (P.v (i + 1) - P.v i) (P.v (i + 1 + 1) - P.v i) = cross2 (ed P i) (ed P (i + 1)) := by
    simp only [cross2, ed, PiLp.sub_apply]; ring
  rw [← this]; exact h

theorem ed_ne_zero (i : Fin M) : ed P i ≠ 0 := by
  intro h; have := cross_consec P i; rw [h] at this; simp [cross2] at this

theorem norm_ed_pos (i : Fin M) : 0 < ‖ed P i‖ := norm_pos_iff.mpr (ed_ne_zero P i)

theorem angle_succ (i : Fin M) : P.angle (i + 1) = InnerProductGeometry.angle (-(ed P i)) (ed P (i + 1)) := by
  unfold ConvPoly.angle cornerAngle EuclideanGeometry.angle
  rw [add_sub_cancel_right]
  simp only [vsub_eq_sub, ed, neg_sub]

theorem step_aux (a b : Plane) (φ : ℝ) (hA : 0 < ‖a‖)
    (hc : Real.cos φ * (‖a‖ * ‖b‖) = -(a 0 * b 0) - a 1 * b 1)
    (hs : a 0 * b 1 - a 1 * b 0 = ‖a‖ * ‖b‖ * Real.sin φ) :
    zc b * (‖a‖ : ℂ) = (‖b‖ : ℂ) * Complex.exp (((Real.pi - φ : ℝ) : ℂ) * Complex.I) * zc a := by
  have hna : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := norm_sq_plane a
  have hexp : Complex.exp (((Real.pi - φ : ℝ) : ℂ) * Complex.I) = ((-Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub]
    all_goals (push_cast; try ring)
  rw [hexp]
  generalize Real.cos φ = c at hc ⊢
  generalize Real.sin φ = s at hs ⊢
  apply mul_left_cancel₀ (show ((‖a‖ : ℝ) : ℂ) ≠ 0 from by exact_mod_cast hA.ne')
  apply Complex.ext
  · simp only [zc, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination (a 0) * hc - (a 1) * hs + (b 0) * hna
  · simp only [zc, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination (a 1) * hc + (a 0) * hs + (b 1) * hna

/-- One step of the rotation: `z(e_{i+1}) |e_i| = |e_{i+1}| e^{i(π-φ)} z(e_i)` with `φ` the interior angle at `v_{i+1}`. -/
theorem step (i : Fin M) :
    zc (ed P (i + 1)) * (‖ed P i‖ : ℂ) =
      (‖ed P (i + 1)‖ : ℂ) * Complex.exp (((Real.pi - P.angle (i + 1) : ℝ) : ℂ) * Complex.I) * zc (ed P i) := by
  have hcr : 0 < cross2 (ed P i) (ed P (i + 1)) := cross_consec P i
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm (-(ed P i)) (ed P (i + 1))
  have hs := abs_cross2 (-(ed P i)) (ed P (i + 1))
  have hneg : cross2 (-(ed P i)) (ed P (i + 1)) = - cross2 (ed P i) (ed P (i + 1)) := by simp [cross2]; ring
  rw [hneg, abs_neg, abs_of_pos hcr, norm_neg] at hs
  rw [inner_plane, norm_neg] at hc
  rw [← angle_succ] at hc hs
  refine step_aux (ed P i) (ed P (i + 1)) (P.angle (i + 1)) (norm_ed_pos P i) ?_ ?_
  · rw [hc]; simp only [PiLp.neg_apply]; ring
  · unfold cross2 at hs; exact hs

theorem zc_inj {u w : Plane} (h : zc u = zc w) : u = w := by
  have h0 : u 0 = w 0 := congrArg Complex.re h
  have h1 : u 1 = w 1 := congrArg Complex.im h
  ext j; fin_cases j
  · exact h0
  · exact h1

theorem zc_neg (u : Plane) : zc (-u) = - zc u := by
  apply Complex.ext <;> simp [zc]

theorem norm_ed_eq_side (i : Fin M) : ‖ed P i‖ = P.side i := by
  unfold ed ConvPoly.side; rw [dist_eq_norm, norm_sub_rev]

/-- Normalised edge direction. -/
noncomputable def uu (i : Fin M) : ℂ := zc (ed P i) / (‖ed P i‖ : ℂ)

theorem uu_succ (hang : ∀ i, P.angle i = P.angle 0) (i : Fin M) :
    uu P (i + 1) = Complex.exp (((Real.pi - P.angle 0 : ℝ) : ℂ) * Complex.I) * uu P i := by
  have h := step P i
  rw [hang (i + 1)] at h
  have hA : (‖ed P i‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ed_pos P i).ne'
  have hB : (‖ed P (i + 1)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ed_pos P (i + 1)).ne'
  unfold uu
  field_simp
  linear_combination h

theorem uu_pow (hang : ∀ i, P.angle i = P.angle 0) (i : Fin M) (n : ℕ) :
    uu P (i + (n : Fin M)) = Complex.exp (((Real.pi - P.angle 0 : ℝ) : ℂ) * Complex.I) ^ n * uu P i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : i + ((n + 1 : ℕ) : Fin M) = (i + (n : Fin M)) + 1 := by push_cast; ring
    rw [this, uu_succ P hang, ih, pow_succ]; ring

/-- Exterior angle `π/k`. -/
theorem ext_angle (k : ℕ) (hk : 0 < k) (hM : M = 2 * k) (hang : ∀ i, P.angle i = P.angle 0) :
    Real.pi - P.angle 0 = Real.pi / k := by
  have hsum := poly_angle_sum P
  have h1 : ∑ i : Fin M, P.angle i = (M : ℝ) * P.angle 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hang i)]; simp
  rw [h1] at hsum
  have hMk : (M : ℝ) = 2 * k := by exact_mod_cast hM
  have h2 : ((M - 2 : ℕ) : ℝ) = 2 * k - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [hMk]
    try ring
  rw [h2, hMk] at hsum
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp
  nlinarith [hsum, Real.pi_pos]

/-- **Key lemma (the extra datum).**  Equal interior angles, `M = 2k`, `l_{i+k} = l_i`  ==>  `e_{i+k} = -e_i`. -/
theorem edges_antipodal_of_equal_angles (k : ℕ) (hk : 0 < k) (hM : M = 2 * k) (hang : ∀ i, P.angle i = P.angle 0)
    (hside : ∀ i : Fin M, P.side (i + (k : Fin M)) = P.side i) (i : Fin M) :
    ed P (i + (k : Fin M)) = - ed P i := by
  have hpow : Complex.exp (((Real.pi - P.angle 0 : ℝ) : ℂ) * Complex.I) ^ k = -1 := by
    rw [← Complex.exp_nat_mul, ext_angle P k hk hM hang]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have : (k : ℂ) * (((Real.pi / k : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  have hu := uu_pow P hang i k
  rw [hpow] at hu
  have hn : ‖ed P (i + (k : Fin M))‖ = ‖ed P i‖ := by rw [norm_ed_eq_side, norm_ed_eq_side, hside]
  have hA : (‖ed P i‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ed_pos P i).ne'
  apply zc_inj
  rw [zc_neg]
  have h1 : zc (ed P (i + (k : Fin M))) = (‖ed P (i + (k : Fin M))‖ : ℂ) * uu P (i + (k : Fin M)) := by
    unfold uu
    have : (‖ed P (i + (k : Fin M))‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ed_pos P _).ne'
    field_simp
  have h2 : zc (ed P i) = (‖ed P i‖ : ℂ) * uu P i := by unfold uu; field_simp
  rw [h1, hu, hn, h2]; ring

/-- Central symmetry from antipodal edges. -/
theorem centrallySymmetric_of_antipodal (k : ℕ) (hk : 0 < k) (hM : M = 2 * k)
    (hE : ∀ i : Fin M, ed P (i + (k : Fin M)) = - ed P i) : CentrallySymmetric P := by
  have hw : ∀ i : Fin M, P.v (i + (k : Fin M)) + P.v i = P.v (0 + (k : Fin M)) + P.v 0 := by
    have step1 : ∀ i : Fin M, P.v (i + 1 + (k : Fin M)) + P.v (i + 1) = P.v (i + (k : Fin M)) + P.v i := by
      intro i
      have h := hE i
      have e1 : i + 1 + (k : Fin M) = i + (k : Fin M) + 1 := by ring
      rw [e1]
      unfold ed at h
      have : P.v (i + (k : Fin M) + 1) - P.v (i + (k : Fin M)) = -(P.v (i + 1) - P.v i) := h
      have := congrArg (fun x => x + (P.v (i + (k : Fin M)) + P.v (i + 1))) this
      simp only at this
      rw [← sub_eq_zero] at this ⊢
      convert this using 1 <;> abel
    have hn : ∀ n : ℕ, P.v ((n : Fin M) + (k : Fin M)) + P.v (n : Fin M) = P.v (0 + (k : Fin M)) + P.v 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, step1]; exact ih
    intro i
    have := hn i.val
    simpa using this
  refine ⟨(1 / 2 : ℝ) • (P.v 0 + P.v (k : Fin M)), ?_⟩
  have h2c : (2 : ℝ) • ((1 / 2 : ℝ) • (P.v 0 + P.v (k : Fin M))) = P.v (k : Fin M) + P.v 0 := by
    rw [smul_smul]; norm_num; abel
  simp only [h2c]
  have hclosed : ∀ x ∈ P.carrier, (P.v (k : Fin M) + P.v 0 - x) ∈ P.carrier := by
    intro x hx i
    have hx' := hx (i + (k : Fin M))
    have hW := hw i
    simp only [zero_add] at hW
    have hed := hE i
    unfold ed at hed
    have hB0 : P.v (i + (k : Fin M) + 1) 0 - P.v (i + (k : Fin M)) 0 = -(P.v (i + 1) 0 - P.v i 0) := by
      have := congrArg (fun w : Plane => w 0) hed; simpa using this
    have hB1 : P.v (i + (k : Fin M) + 1) 1 - P.v (i + (k : Fin M)) 1 = -(P.v (i + 1) 1 - P.v i 1) := by
      have := congrArg (fun w : Plane => w 1) hed; simpa using this
    have hW0 : P.v (i + (k : Fin M)) 0 + P.v i 0 = P.v (k : Fin M) 0 + P.v 0 0 := by
      have := congrArg (fun w : Plane => w 0) hW; simpa using this
    have hW1 : P.v (i + (k : Fin M)) 1 + P.v i 1 = P.v (k : Fin M) 1 + P.v 0 1 := by
      have := congrArg (fun w : Plane => w 1) hW; simpa using this
    have key : cross2 (P.v (i + 1) - P.v i) (P.v (k : Fin M) + P.v 0 - x - P.v i) =
        cross2 (P.v (i + (k : Fin M) + 1) - P.v (i + (k : Fin M))) (x - P.v (i + (k : Fin M))) := by
      simp only [cross2, PiLp.sub_apply, PiLp.add_apply]
      linear_combination (-(P.v (i + 1) 0 - P.v i 0)) * hW1 + (P.v (i + 1) 1 - P.v i 1) * hW0
        - (x 1 - P.v (i + (k : Fin M)) 1) * hB0 + (x 0 - P.v (i + (k : Fin M)) 0) * hB1
    show 0 ≤ cross2 (P.v (i + 1) - P.v i) (P.v (k : Fin M) + P.v 0 - x - P.v i)
    rw [key]; exact hx'
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hclosed x hx
  · intro hy
    exact ⟨P.v (k : Fin M) + P.v 0 - y, hclosed y hy, sub_sub_cancel _ _⟩

theorem ofNat_cast_fin (k : ℕ) : (Fin.ofNat M k : Fin M) = (k : Fin M) := by
  first | rfl | simp [Fin.ofNat_eq_cast]

theorem centrallySymmetric_of_periodic (k : ℕ) (hk : 0 < k) (hM : M = 2 * k) (hang : ∀ i, P.angle i = P.angle 0)
    (hside : ∀ i : Fin M, P.side (i + (k : Fin M)) = P.side i) : CentrallySymmetric P :=
  centrallySymmetric_of_antipodal P k hk hM (edges_antipodal_of_equal_angles P k hk hM hang hside)

end

variable {N M : ℕ} [NeZero M]

theorem centrallySymmetric_of_concl5 {C : CongruentRegionDissection N} {P : ConvPoly M} (h : Concl5 C P) : CentrallySymmetric P := by
  obtain ⟨k, hM, hk, -, hang, hsym, -⟩ := h
  refine centrallySymmetric_of_periodic P k (by omega) hM (fun i => ?_) (fun i => ?_)
  · rw [hang i, hang 0]
  · have := hsym i; rw [ofNat_cast_fin] at this; exact this.symm

theorem centrallySymmetric_of_concl6 {C : CongruentRegionDissection N} {P : ConvPoly M} (h : Concl6 C P) : CentrallySymmetric P := by
  obtain ⟨hM, -, hsym, hang, -⟩ := h
  refine centrallySymmetric_of_periodic P 3 (by omega) (by omega) (fun i => ?_) (fun i => ?_)
  · rw [hang i, hang 0]
  · have := hsym i
    have h3 : ((3 : ℕ) : Fin M) = (3 : Fin M) := Nat.cast_ofNat
    rw [h3]; exact this.symm

/-- (v) as printed (`Concl5P`) together with geometric central symmetry. -/
def Concl5G (C : CongruentRegionDissection N) (P : ConvPoly M) : Prop := Concl5P C P ∧ CentrallySymmetric P
/-- (vi) together with geometric central symmetry. -/
def Concl6G (C : CongruentRegionDissection N) (P : ConvPoly M) : Prop := Concl6 C P ∧ CentrallySymmetric P

def Thm21ConclG (C : CongruentRegionDissection N) (P : ConvPoly M) : Prop :=
  Concl1 C P ∨ Concl2 C P ∨ Concl3 C P ∨ Concl4 C P ∨ Concl5G C P ∨ Concl6G C P ∨ Concl7 C P ∨ Concl8 C P ∨ Concl9 C P

theorem thm21ConclP_to_G {C : CongruentRegionDissection N} {P : ConvPoly M} (h : Thm21ConclP C P) : Thm21ConclG C P := by
  unfold Thm21ConclP at h; unfold Thm21ConclG
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, centrallySymmetric_of_concl5 (concl5P_to_concl5 h)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, centrallySymmetric_of_concl6 h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- **Theorem 2.1 with (v) as printed and (v), (vi) carrying genuine geometric central symmetry of the target polygon.** -/
theorem theorem21_unconditional_geometric (N M : ℕ) [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C) :
    Thm21ConclG T.C T.P ∨ (RegularPQ (relabel T.C sw01) ∧ Concl5G (relabel T.C sw01) T.P) := by
  rcases theorem21_unconditional_printed_v N M T hreg with h | ⟨hr, h⟩
  · exact Or.inl (thm21ConclP_to_G h)
  · exact Or.inr ⟨hr, h, centrallySymmetric_of_concl5 (concl5P_to_concl5 h)⟩

/-- (v) of Theorem 2.1 with geometric central symmetry. -/
theorem theorem21_unconditional_geometric_v (N M : ℕ) [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C) :
    (Concl5P T.C T.P → CentrallySymmetric T.P) ∧ (Concl5P (relabel T.C sw01) T.P → CentrallySymmetric T.P) ∧
    (Thm21ConclG T.C T.P ∨ (RegularPQ (relabel T.C sw01) ∧ Concl5G (relabel T.C sw01) T.P)) :=
  ⟨fun h => centrallySymmetric_of_concl5 (concl5P_to_concl5 h), fun h => centrallySymmetric_of_concl5 (concl5P_to_concl5 h),
    theorem21_unconditional_geometric N M T hreg⟩

/-- (vi) of Theorem 2.1 with geometric central symmetry. -/
theorem theorem21_unconditional_geometric_vi (N M : ℕ) [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C) :
    (Concl6 T.C T.P → CentrallySymmetric T.P) ∧
    (Thm21ConclG T.C T.P ∨ (RegularPQ (relabel T.C sw01) ∧ Concl5G (relabel T.C sw01) T.P)) :=
  ⟨centrallySymmetric_of_concl6, theorem21_unconditional_geometric N M T hreg⟩


/-- Witness (non-vacuity of `CentrallySymmetric` on genuine `ConvPoly`s): every quadrilateral `ConvPoly 4` with `v_0 + v_2 = v_1 + v_3`
(parallelogram, rectangle) is centrally symmetric; centre `(v_0 + v_2)/2`. -/
theorem centrallySymmetric_of_parallelogram (P : ConvPoly 4) (hpg : ∀ i : Fin 4, P.v i + P.v (i + 2) = P.v (i + 1) + P.v (i + 3)) :
    CentrallySymmetric P := by
  refine centrallySymmetric_of_antipodal P 2 (by norm_num) rfl (fun i => ?_)
  have h2 : ((2 : ℕ) : Fin 4) = 2 := by decide
  rw [h2]; unfold ed
  have e : i + 2 + 1 = i + 3 := by ring
  rw [e]
  have h := hpg i
  ext j
  have hj := congrArg (fun w : Plane => w j) h
  simp only [PiLp.add_apply] at hj
  simp only [PiLp.sub_apply, PiLp.neg_apply]
  linarith

/-- The parallelogram `O, O+u, O+u+w, O+w` (any `u, w` with `cross2 u w > 0`, in particular a rectangle) is centrally symmetric. -/
theorem pgPoly_centrallySymmetric (O u w : Plane) (hc : 0 < cross2 u w) :
    CentrallySymmetric (Erdos634.Laczkovich.L2B7F.pgPoly O u w hc) := by
  refine centrallySymmetric_of_parallelogram _ (fun i => ?_)
  show ![O, O + u, O + u + w, O + w] i + ![O, O + u, O + u + w, O + w] (i + 2) =
    ![O, O + u, O + u + w, O + w] (i + 1) + ![O, O + u, O + u + w, O + w] (i + 3)
  fin_cases i <;> simp <;> abel

end Erdos634.Draft.LaczFormal.CS

#print axioms Erdos634.Draft.LaczFormal.CS.theorem21_unconditional_geometric
#print axioms Erdos634.Draft.LaczFormal.CS.pgPoly_centrallySymmetric
