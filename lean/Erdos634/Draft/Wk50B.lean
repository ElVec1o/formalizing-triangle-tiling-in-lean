import Erdos634.Draft.Wk50A
import Erdos634.Draft.Wk48H

/-!
# Wk50B: the frame at the side `V_0 V_1` (DCG 19 Lemma 7, atom R1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
For consecutive points `p, V0, V1, V2` (sides `a = V0 - p`, `e = V1 - V0`, `f = V2 - V1`, all nonzero) with interior angle `gamma` or `gamma + pi` at `V0` and `delta` or `delta + pi` at `V1`
(`gamma + delta = pi`), put `L = |e|`, `J z = (-z_1, z_0)` and the unit vector `u = (cos gamma / L) e + (sin gamma / L) J e` (the direction of the bases of the trapezoids).  `frame_lemma`:
* `<e,u> = L cos gamma`, `crs u e = - L sin gamma` (so `e` lies on the clockwise side of `u`, at the angle `gamma`; the trapezoid's `c` is `cot gamma`);
* `a = - lam u` (convex `V0`, angle `gamma`) or `a = lam u` (reflex `V0`, angle `gamma + pi`), `lam = |a|`: the point `U_1 = V0 + b u` lies on the ray `p V0` (between `p` and `V0` or beyond `V0`: the print's "a point of the ray");
* `f = mu u` (convex `V1`, angle `delta`) or `f = - mu u` (reflex `V1`, angle `delta + pi`), `mu = |f|`: `U_2 = V1 + t u` lies on the ray `V2 V1`.
All four cases of the print's sign discussion come out of one formula: the outgoing direction is the incoming direction rotated by the turn `pi - angle` (`vec_turn_out`, `vec_turn_in`).
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48

/-- rotation by a right angle (counterclockwise) -/
def Jr (z : Plane) : Plane := !₂[-(z 1), z 0]

theorem Jr_0 (z : Plane) : Jr z 0 = -(z 1) := by simp [Jr]
theorem Jr_1 (z : Plane) : Jr z 1 = z 0 := by simp [Jr]

theorem crs_ext (a b c d : Plane) (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem inner_Jr_self (e : Plane) : ⟪e, Jr e⟫ = 0 := by
  rw [inner_eq, Jr_0, Jr_1]; ring

theorem crs_Jr_self (e : Plane) : crs (Jr e) e = -‖e‖ ^ 2 := by
  rw [norm_sq_eq]; unfold crs; rw [Jr_0, Jr_1]; ring

theorem norm_Jr (e : Plane) : ‖Jr e‖ = ‖e‖ := by
  have h : ‖Jr e‖ ^ 2 = ‖e‖ ^ 2 := by rw [norm_sq_eq, norm_sq_eq, Jr_0, Jr_1]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- the incoming side `V - p` in terms of the outgoing side `q - V` and the turn at `V` -/
theorem vec_turn_in (p V q : Plane) (hp : p ≠ V) (hq : q ≠ V) :
    V - p = (‖V - p‖ / ‖q - V‖) • (Real.cos (Real.pi - intAngle3 p V q) • (q - V) - Real.sin (Real.pi - intAngle3 p V q) • Jr (q - V)) := by
  obtain ⟨c, s⟩ := turn_cos_sin p V q hp hq
  have ha : 0 < ‖V - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hp))
  have hb : 0 < ‖q - V‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  set a := V - p with hadef
  set e := q - V with hedef
  have h1 : ⟪a, e⟫ = ‖a‖ * ‖e‖ * Real.cos (Real.pi - intAngle3 p V q) := by rw [c]; field_simp
  have h2 : crs a e = ‖a‖ * ‖e‖ * Real.sin (Real.pi - intAngle3 p V q) := by rw [s]; field_simp
  rw [inner_eq] at h1
  unfold crs at h2
  have hL : ‖e‖ ^ 2 = e 0 ^ 2 + e 1 ^ 2 := norm_sq_eq e
  set x := Real.cos (Real.pi - intAngle3 p V q)
  set y := Real.sin (Real.pi - intAngle3 p V q)
  have k0 : ‖e‖ * (a 0 * ‖e‖ - ‖a‖ * (x * e 0 + y * e 1)) = 0 := by
    linear_combination (a 0) * hL + (e 0) * h1 + (e 1) * h2
  have k1 : ‖e‖ * (a 1 * ‖e‖ - ‖a‖ * (x * e 1 - y * e 0)) = 0 := by
    linear_combination (a 1) * hL + (e 1) * h1 - (e 0) * h2
  have k0' : a 0 = ‖a‖ * (x * e 0 + y * e 1) / ‖e‖ := by
    rw [eq_div_iff hb.ne']
    rcases mul_eq_zero.mp k0 with h | h
    · exact absurd h hb.ne'
    · linarith
  have k1' : a 1 = ‖a‖ * (x * e 1 - y * e 0) / ‖e‖ := by
    rw [eq_div_iff hb.ne']
    rcases mul_eq_zero.mp k1 with h | h
    · exact absurd h hb.ne'
    · linarith
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Jr_0]
    rw [k0']; ring
  · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Jr_1]
    rw [k1']; ring

/-- the outgoing side `q - V` is the incoming one rotated by the turn `pi - angle` -/
theorem vec_turn_out (p V q : Plane) (hp : p ≠ V) (hq : q ≠ V) :
    q - V = (‖q - V‖ / ‖V - p‖) • (Real.cos (Real.pi - intAngle3 p V q) • (V - p) + Real.sin (Real.pi - intAngle3 p V q) • Jr (V - p)) := by
  obtain ⟨c, s⟩ := turn_cos_sin p V q hp hq
  have ha : 0 < ‖V - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hp))
  have hb : 0 < ‖q - V‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  set a := V - p with hadef
  set e := q - V with hedef
  have h1 : ⟪a, e⟫ = ‖a‖ * ‖e‖ * Real.cos (Real.pi - intAngle3 p V q) := by rw [c]; field_simp
  have h2 : crs a e = ‖a‖ * ‖e‖ * Real.sin (Real.pi - intAngle3 p V q) := by rw [s]; field_simp
  rw [inner_eq] at h1
  unfold crs at h2
  have hL : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := norm_sq_eq a
  set x := Real.cos (Real.pi - intAngle3 p V q)
  set y := Real.sin (Real.pi - intAngle3 p V q)
  have k0 : ‖a‖ * (e 0 * ‖a‖ - ‖e‖ * (x * a 0 - y * a 1)) = 0 := by
    linear_combination (e 0) * hL + (a 0) * h1 - (a 1) * h2
  have k1 : ‖a‖ * (e 1 * ‖a‖ - ‖e‖ * (x * a 1 + y * a 0)) = 0 := by
    linear_combination (e 1) * hL + (a 1) * h1 + (a 0) * h2
  have k0' : e 0 = ‖e‖ * (x * a 0 - y * a 1) / ‖a‖ := by
    rw [eq_div_iff ha.ne']
    rcases mul_eq_zero.mp k0 with h | h
    · exact absurd h ha.ne'
    · linarith
  have k1' : e 1 = ‖e‖ * (x * a 1 + y * a 0) / ‖a‖ := by
    rw [eq_div_iff ha.ne']
    rcases mul_eq_zero.mp k1 with h | h
    · exact absurd h ha.ne'
    · linarith
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Jr_0]
    rw [k0']; ring
  · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Jr_1]
    rw [k1']; ring

end Erdos634.Draft.Wk50
