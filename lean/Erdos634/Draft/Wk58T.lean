import Erdos634.Draft.Wk58R5

/-!
# Wk58T: the degenerate case `a_k = q^{k-1} a_1` (no parallelogram): the two fans alone are regular (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "The point `W` coincides with `V_k` if `a_k = q^{k-1} a_1`", then `W' = V_0` and the parallelogram `W' V_0 W V_k`
degenerates to the segment `V_0 V_k`).

`FanData.regular_dissection_deg`: with `S = Z_0 + Z_k` the defects of the fan and its reflection cancel (`psi Z_0 = Z_k`, `psi Z_k = Z_0`), and the line `g_0 = 0` separates them.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem regular_dissection_deg (A : Set Plane) (hAc : Convex ℝ A) (hψA : ∀ y ∈ A, (F.Z 0 + F.Z k) - y ∈ A)
    (hZA : ∀ j ≤ k, F.Z j ∈ A) (hEA : F.E ∈ A)
    (hside : ∀ x ∈ A, ∀ i < k, 0 ≤ cross2 (F.Z (i + 1) - F.Z i) (x - F.Z i)) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = F.M0 ∧ C.region = A ∧ RegularPQ C := by
  classical
  set S : Plane := F.Z 0 + F.Z k with hSdef
  have h1 := F.ld_fan (m := k) le_rfl
  have h3 := F.ld_fan_psi S (m := k) le_rfl
  have hC : F.x * (S 1 - 2 * F.E 1) - F.y * (S 0 - 2 * F.E 0) = 0 := by
    simp only [hSdef, PiLp.add_apply, Z_coord0, Z_coord1, zX_zero, zY_zero, zX_k, zY_k]
    ring
  have hne : mkPt (zX F.q F.d F.x F.y 0) (zY F.q F.d F.x F.y 0) ≠ 0 := zvec_ne F.q F.d F.x F.y F.hq F.hz 0
  have hQ1 : ∀ z ∈ (⋃ j ∈ Finset.range k, (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier),
      0 ≤ cross2 (mkPt (zX F.q F.d F.x F.y 0) (zY F.q F.d F.x F.y 0)) (z - F.E) := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨j, hj, hzj⟩ := hz
    rw [← gF_eq]
    exact fan_sub_pos F.E F.hq F.hd0 F.hd1 F.hz F.hkd hj hzj
  have hQ2 : ∀ z ∈ (⋃ j ∈ Finset.range k, (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier),
      cross2 (mkPt (zX F.q F.d F.x F.y 0) (zY F.q F.d F.x F.y 0)) (z - F.E) ≤ 0 := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨j, hj, y, hy, rfl⟩ := hz
    rw [← gF_eq]
    show gF F.E F.q F.d F.x F.y 0 (S - y) ≤ 0
    rw [F.gF0_psi, hC]
    have h0 := fan_sub_pos F.E F.hq F.hd0 F.hd1 F.hz F.hkd hj hy
    linarith
  have d13 : Disjoint (interior (⋃ j ∈ Finset.range k, (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier))
      (interior (⋃ j ∈ Finset.range k, (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier)) :=
    (cross_sep F.E _ hne 0 hQ2 hQ1).symm
  have h13 := LD.union h1 h3 d13
  have e1 : S - F.Z 0 = F.Z k := by rw [hSdef]; abel
  have e2 : S - F.Z k = F.Z 0 := by rw [hSdef]; abel
  obtain ⟨N, C, hm0, hr, hreg⟩ := LD.regular (LD.congr_d h13 (fun X => by
    simp only [e1, e2]
    split_ifs <;> omega))
  refine ⟨N, C, hm0, ?_, hreg⟩
  rw [hr]
  have hZ0 : F.Z 0 ∈ A := hZA 0 (by omega)
  ext x
  constructor
  · rintro (hx | hx)
    · simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx
      obtain ⟨j, hj, hxj⟩ := hx
      exact F.fan_sub_A A hAc hZA hEA hj hxj
    · simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx
      obtain ⟨j, hj, y, hy, rfl⟩ := hx
      exact hψA y (F.fan_sub_A A hAc hZA hEA hj hy)
  · intro hx
    by_cases hg : 0 ≤ gF F.E F.q F.d F.x F.y 0 x
    · left
      obtain ⟨i, hi, hxi⟩ := sector F.E F.hq F.hd0 F.hd1 F.hz F.hkd x hg (fun i hi => hside x hx i hi)
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨i, hi, hxi⟩
    · push Not at hg
      right
      have hy := hψA x hx
      have hgy : 0 ≤ gF F.E F.q F.d F.x F.y 0 (S - x) := by
        rw [F.gF0_psi, hC]; linarith
      obtain ⟨i, hi, hxi⟩ := sector F.E F.hq F.hd0 F.hd1 F.hz F.hkd (S - x) hgy
        (fun i hi => hside (S - x) hy i hi)
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨i, hi, S - x, hxi, by show S - (S - x) = x; abel⟩

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.FanData.regular_dissection_deg
