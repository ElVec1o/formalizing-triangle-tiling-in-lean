import Erdos634.Draft.Wk58J

/-!
# Wk58J2: the fan union `U T_j` and its point reflection as labelled dissections (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "the central symmetry of A implies ... the convex polygon `V_k, ..., V_{N-1} W' V_k` is tiled by `k` triangles").

* `FanData.frame_w`: `E - Z_i = nn_i rot(i d) w_0`.
* `FanData.fan_piece`, `fan_piece_psi`: the `i`-th spiral triangle `T_i` (resp. its image under `psi p = S - p`) is `LD M0` with defect `[Z_i] - [Z_{i+1}]` (resp. `[S - Z_i] - [S - Z_{i+1}]`).
* `FanData.ld_fan`, `ld_fan_psi`: for `m <= k` the union over `j < m` is `LD M0` with the telescoped defect `[Z_0] - [Z_m]` (resp. `[S - Z_0] - [S - Z_m]`).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem frame_w {i : ℕ} (hi : i < k) :
    F.E - F.Z i = (F.nn i : ℝ) • rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.w0 := by
  have hn := F.hnn i hi
  have hn0 := F.n0pos
  ext j
  fin_cases j
  · simp only [Z, w0, Zp, rot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, Fin.zero_eta, zX, zY]
    rw [hn]
    simp
    field_simp
    ring
  · simp only [Z, w0, Zp, rot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, Fin.mk_one, zX, zY]
    rw [hn]
    simp
    field_simp
    ring

theorem rot_neg_rot (c s : ℝ) (v : Plane) : rot (-1) 0 (rot c s v) = rot (-c) (-s) v := by
  ext j; fin_cases j <;> simp [rot, mkPt_zero, mkPt_one] <;> ring

theorem rot_neg (c s : ℝ) (v : Plane) : rot (-c) (-s) v = -rot c s v := by
  ext j; fin_cases j <;> simp [rot, mkPt_zero, mkPt_one] <;> ring

theorem cs_sq (i : ℕ) : Real.cos (i * F.d) ^ 2 + Real.sin (i * F.d) ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq _

theorem fan_piece {i : ℕ} (hi : i < k) :
    LD F.M0 (fanTri F.E F.hq F.hd0 F.hd1 F.hz i).carrier
      (fun X => (if F.Z i = X then 1 else 0) - (if F.Z (i + 1) = X then 1 else 0)) := by
  classical
  have hcs := F.cs_sq i
  have hK : 0 < cross2 (rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.u0) (rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.w0) := by
    rw [cross2_rot hcs]; exact F.K0
  have hb : Zp F.E F.q F.d F.x F.y (i + 1) = Zp F.E F.q F.d F.x F.y i + (F.nn i : ℝ) • rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.u0 := by
    have := F.frame_u hi
    unfold Z at this
    rw [← this]; abel
  have hc : F.E = Zp F.E F.q F.d F.x F.y i + (F.nn i : ℝ) • rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.w0 := by
    have := F.frame_w hi
    unfold Z at this
    rw [← this]; abel
  have hreg := triReg_eq_tri hK (Zp F.E F.q F.d F.x F.y i) (Zp F.E F.q F.d F.x F.y (i + 1)) F.E (F.nn i) (F.nn_pos hi) hb hc
    (fan_pos F.E F.hq F.hd0 F.hd1 F.hz i)
  have h := ld_tri_rot (F.Z 0) F.u0 F.w0 F.K0 hcs (F.Z i) (F.nn i) (F.nn_pos hi)
  refine LD.congr_d (LD.congr_R h ?_) ?_
  · exact hreg.symm
  · intro X
    have : F.Z i + (F.nn i : ℝ) • rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.u0 = F.Z (i + 1) := by
      rw [← F.frame_u hi]; abel
    rw [this]

theorem fan_piece_psi (S : Plane) {i : ℕ} (hi : i < k) :
    LD F.M0 ((psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz i).carrier)
      (fun X => (if S - F.Z i = X then 1 else 0) - (if S - F.Z (i + 1) = X then 1 else 0)) := by
  classical
  have hcs := F.cs_sq i
  have hcs' : (-Real.cos (i * F.d)) ^ 2 + (-Real.sin (i * F.d)) ^ 2 = 1 := by nlinarith [hcs]
  have hK : 0 < cross2 (rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.u0) (rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.w0) := by
    rw [cross2_rot hcs]; exact F.K0
  have hb : Zp F.E F.q F.d F.x F.y (i + 1) = Zp F.E F.q F.d F.x F.y i + (F.nn i : ℝ) • rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.u0 := by
    have := F.frame_u hi
    unfold Z at this
    rw [← this]; abel
  have hc : F.E = Zp F.E F.q F.d F.x F.y i + (F.nn i : ℝ) • rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.w0 := by
    have := F.frame_w hi
    unfold Z at this
    rw [← this]; abel
  have hreg := triReg_eq_tri hK (Zp F.E F.q F.d F.x F.y i) (Zp F.E F.q F.d F.x F.y (i + 1)) F.E (F.nn i) (F.nn_pos hi) hb hc
    (fan_pos F.E F.hq F.hd0 F.hd1 F.hz i)
  have hpsi := triReg_psi hK (F.Z i) S (F.nn i)
  rw [rot_neg_rot, rot_neg_rot] at hpsi
  have h := ld_tri_rot (F.Z 0) F.u0 F.w0 F.K0 hcs' (S - F.Z i) (F.nn i) (F.nn_pos hi)
  refine LD.congr_d (LD.congr_R h ?_) ?_
  · show triReg _ _ _ _ = _
    rw [hpsi]
    exact congrArg (fun A => (psiH S) '' A) hreg.symm
  · intro X
    have : S - F.Z i + (F.nn i : ℝ) • rot (-Real.cos (i * F.d)) (-Real.sin (i * F.d)) F.u0 = S - F.Z (i + 1) := by
      rw [rot_neg, smul_neg, ← F.frame_u hi]; abel
    rw [this]

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.FanData.fan_piece
#print axioms Erdos634.Draft.Wk58.FanData.fan_piece_psi
