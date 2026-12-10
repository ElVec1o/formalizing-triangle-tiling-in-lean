import Erdos634.Draft.Wk58J3

/-!
# Wk58K: assembly of the two fans and the parallelogram: zero defect, regular (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, Fig. 1: `A` is decomposed into the two fans and the parallelogram `W' V_0 W V_k`, "the tiling obtained is regular").

`FanData.assemble_regular`: with `Q_1 = U_{j<k} T_j`, `Q_2 = psi Q_1` (`psi p = S - p`) and the parallelogram `Pi = {Z_0 + s x_a + t x_c : 0 <= s <= p, 0 <= t <= m}` (slots `(beta, gamma, alpha)`,
Gram data matching the model), the union `Q_1 u Pi u Q_2` has a `RegularPQ` congruent region dissection with model `M0`.  The defect of the three pieces sums to zero as an identity of indicator
functions; the interiors of the three pieces are separated by the two parallel lines `g_0 = 0` and `g_0 = m cross2 z_0 x_c`.
Hypotheses beyond the data: `Z_k = Z_0 + p x_a`, `S = Z_0 + Z_k + m x_c` (so `psi Z_0 = V_k`, `psi Z_k = W'`), and `cross2 z_0 x_c <= 0` (the unsplit corner of `Pi` is on the correct side).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem zX_zero : zX F.q F.d F.x F.y 0 = F.x := by simp [zX]
theorem zY_zero : zY F.q F.d F.x F.y 0 = F.y := by simp [zY]
theorem zX_k : zX F.q F.d F.x F.y k = -(F.q ^ k) * F.x := by
  unfold zX; rw [F.hkd, Real.cos_pi, Real.sin_pi]; ring
theorem zY_k : zY F.q F.d F.x F.y k = -(F.q ^ k) * F.y := by
  unfold zY; rw [F.hkd, Real.cos_pi, Real.sin_pi]; ring

theorem Z_coord0 (i : ℕ) : F.Z i 0 = F.E 0 + zX F.q F.d F.x F.y i := by simp [Z, Zp, mkPt_zero]
theorem Z_coord1 (i : ℕ) : F.Z i 1 = F.E 1 + zY F.q F.d F.x F.y i := by simp [Z, Zp, mkPt_one]

theorem gF0_psi (S p : Plane) :
    gF F.E F.q F.d F.x F.y 0 (S - p) =
      (F.x * (S 1 - 2 * F.E 1) - F.y * (S 0 - 2 * F.E 0)) - gF F.E F.q F.d F.x F.y 0 p := by
  unfold gF
  rw [zX_zero, zY_zero]
  simp only [PiLp.sub_apply]
  ring

/-- `g_0` on the parallelogram. -/
theorem gF0_par {p : ℕ} (hp : 1 ≤ p) {xa xc : Plane}
    (hP : F.Z k = F.Z 0 + (p : ℝ) • xa) (s t : ℝ) :
    gF F.E F.q F.d F.x F.y 0 (pq (F.Z 0) xa xc s t) = t * (F.x * xc 1 - F.y * xc 0) := by
  have hpR : (p : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ p := by exact_mod_cast hp
                               linarith
  have h0 := congrArg (fun z : Plane => z 0) hP
  have h1 := congrArg (fun z : Plane => z 1) hP
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z_coord0, Z_coord1, zX_zero, zY_zero, zX_k, zY_k] at h0 h1
  have key : F.x * xa 1 - F.y * xa 0 = 0 := by
    apply mul_left_cancel₀ hpR
    linear_combination (-F.x) * h1 + F.y * h0
  unfold gF
  rw [zX_zero, zY_zero]
  simp only [pq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z_coord0, Z_coord1, zX_zero, zY_zero]
  linear_combination s * key

theorem assemble_regular (S : Plane) (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (xa xc : Plane) (hK : 0 < cross2 xa xc)
    (hu : ‖xa‖ = dist (F.M0.pts 1) (F.M0.pts 2)) (hw : ‖xc‖ = dist (F.M0.pts 1) (F.M0.pts 0))
    (huw : ‖xa - xc‖ = dist (F.M0.pts 2) (F.M0.pts 0))
    (hP : F.Z k = F.Z 0 + (p : ℝ) • xa) (hS : S = F.Z 0 + F.Z k + (m : ℝ) • xc)
    (hsgn : F.x * xc 1 - F.y * xc 0 ≤ 0) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = F.M0 ∧
      C.region = ((⋃ j ∈ Finset.range k, (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier) ∪ rectReg xa xc (F.Z 0) p m) ∪
        (⋃ j ∈ Finset.range k, (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier) ∧ RegularPQ C := by
  classical
  have h1 := F.ld_fan (m := k) le_rfl
  have h2 := ld_rect hK (F.Z 0) F.M0 hu hw huw p m hp hm
  have h3 := F.ld_fan_psi S (m := k) le_rfl
  set c0 : ℝ := (m : ℝ) * (F.x * xc 1 - F.y * xc 0) with hc0
  have hc0le : c0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hsgn
  have hne : mkPt (zX F.q F.d F.x F.y 0) (zY F.q F.d F.x F.y 0) ≠ 0 := zvec_ne F.q F.d F.x F.y F.hq F.hz 0
  -- sides of the lines
  have hQ1 : ∀ z ∈ (⋃ j ∈ Finset.range k, (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier),
      0 ≤ cross2 (mkPt (zX F.q F.d F.x F.y 0) (zY F.q F.d F.x F.y 0)) (z - F.E) := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨j, hj, hzj⟩ := hz
    rw [← gF_eq]
    exact fan_sub_pos F.E F.hq F.hd0 F.hd1 F.hz F.hkd hj hzj
  have hPi : ∀ z ∈ rectReg xa xc (F.Z 0) p m, c0 ≤ cross2 (mkPt (zX F.q F.d F.x F.y 0) (zY F.q F.d F.x F.y 0)) (z - F.E) ∧
      cross2 (mkPt (zX F.q F.d F.x F.y 0) (zY F.q F.d F.x F.y 0)) (z - F.E) ≤ 0 := by
    intro z hz
    obtain ⟨s, t, rfl, hs0, hs1, ht0, ht1⟩ := hz
    rw [← gF_eq, F.gF0_par hp hP]
    have hm' : (t : ℝ) ≤ m := ht1
    constructor
    · rw [hc0]; nlinarith
    · nlinarith
  have hQ2 : ∀ z ∈ (⋃ j ∈ Finset.range k, (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier),
      cross2 (mkPt (zX F.q F.d F.x F.y 0) (zY F.q F.d F.x F.y 0)) (z - F.E) ≤ c0 := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨j, hj, y, hy, rfl⟩ := hz
    rw [← gF_eq]
    show gF F.E F.q F.d F.x F.y 0 (S - y) ≤ c0
    rw [F.gF0_psi]
    have h0 := fan_sub_pos F.E F.hq F.hd0 F.hd1 F.hz F.hkd hj hy
    have hC : F.x * (S 1 - 2 * F.E 1) - F.y * (S 0 - 2 * F.E 0) = c0 := by
      have e0 := congrArg (fun z : Plane => z 0) hS
      have e1 := congrArg (fun z : Plane => z 1) hS
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z_coord0, Z_coord1, zX_zero, zY_zero, zX_k, zY_k] at e0 e1
      rw [hc0, e0, e1]
      ring
    rw [hC]; linarith
  -- disjointness
  have d12 : Disjoint (interior (⋃ j ∈ Finset.range k, (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier)) (interior (rectReg xa xc (F.Z 0) p m)) := by
    refine (cross_sep F.E _ hne 0 (fun z hz => (hPi z hz).2) hQ1).symm
  have d13 : Disjoint (interior (⋃ j ∈ Finset.range k, (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier))
      (interior (⋃ j ∈ Finset.range k, (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier)) := by
    refine (cross_sep F.E _ hne 0 (fun z hz => (hQ2 z hz).trans hc0le) hQ1).symm
  have d23 : Disjoint (interior (rectReg xa xc (F.Z 0) p m))
      (interior (⋃ j ∈ Finset.range k, (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier)) := by
    refine (cross_sep F.E _ hne c0 hQ2 (fun z hz => (hPi z hz).1)).symm
  have h12 := LD.union h1 h2 d12
  have d123 : Disjoint (interior ((⋃ j ∈ Finset.range k, (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier) ∪ rectReg xa xc (F.Z 0) p m))
      (interior (⋃ j ∈ Finset.range k, (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier)) := by
    refine interior_union_disj ?_ ?_ d13 d23
    · exact h1.closed
    · exact h2.closed
  have h123 := LD.union h12 h3 d123
  have e1 : F.Z 0 + (m : ℝ) • xc = S - F.Z k := by rw [hS]; abel
  have e2 : F.Z k + (m : ℝ) • xc = S - F.Z 0 := by rw [hS]; abel
  have e3 : F.Z 0 + (p : ℝ) • xa = F.Z k := hP.symm
  refine LD.regular (LD.congr_d h123 (fun X => ?_))
  simp only [e1, e2, e3]
  clear h1 h2 h3 h12 h123 d12 d13 d23 d123 hQ1 hQ2 hPi
  split_ifs <;> omega

end FanData

end Erdos634.Draft.Wk58
