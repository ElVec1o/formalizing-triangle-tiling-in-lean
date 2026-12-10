import Erdos634.Draft.Wk58T

/-!
# Wk58T2: `poly_regular_deg`: the polygon-level regular dissection when `a_k = q^{k-1} a_1` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "The point `W` coincides with `V_k` if `a_k = q^{k-1} a_1`").
Same hypotheses as `SpData.poly_regular` except that there is no parallelogram: `s_{k-1} = q^{k-1} s_0`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36 Erdos634.Draft.Wk35 Erdos634.Laczkovich9z3 Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.Wk58

namespace SpData
variable {M k : ℕ} [NeZero M] {hM : M = 2 * k} {hk : 2 ≤ k} {P : ConvPoly M} {q : ℝ}

theorem poly_regular_deg (hk4 : 4 ≤ k) (ha : ∀ i, P.angle i = P.angle 0) (hside : ∀ i, P.side i = P.side (i + Fin.ofNat M k))
    (D : SpData hM hk P q) (hq : 0 < q) (n0 : ℕ) (hn0 : 1 ≤ n0) (nn : ℕ → ℕ) (hnn : ∀ i < k, (nn i : ℝ) = q ^ i * n0)
    (hdeg : P.side ⟨k - 1, by omega⟩ = q ^ (k - 1) * P.side ⟨0, by omega⟩) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = (D.fan hq n0 hn0 nn hnn).M0 ∧ C.region = P.carrier ∧ RegularPQ C := by
  have hk1 : 1 ≤ k := by omega
  have hM3 : 3 ≤ M := P.three_le
  set F := D.fan hq n0 hn0 nn hnn with hF
  have hs0 := Erdos634.Laczkovich9z3.side_pos P ⟨0, by omega⟩
  have hsl := Erdos634.Laczkovich9z3.side_pos P ⟨k - 1, by omega⟩
  set s0 := P.side ⟨0, by omega⟩ with hs0def
  set sl := P.side ⟨k - 1, by omega⟩ with hsldef
  set θ : ℝ := ((k - 1 : ℕ) : ℝ) * (Real.pi / k) with hθ
  set ru := rotu D.u0 D.u1 θ with hru
  have F1 : ∀ j (hj : j < k), F.Z j = P.v ⟨j, by omega⟩ := fun j hj => D.fan_Z_lt hq n0 hn0 nn hnn hj
  have F2 : F.Z k = F.Z (k - 1) + (q ^ (k - 1) * s0) • ru := D.fan_Zk hq n0 hn0 nn hnn hk1
  have F3 : P.v ⟨k, by omega⟩ = P.v ⟨k - 1, by omega⟩ + sl • ru := D.V_k_eq hk1
  have F4 : P.v (⟨k - 1, by omega⟩ + 1) - P.v ⟨k - 1, by omega⟩ = sl • ru := D.edge_vec (k - 1) (by omega)
  have ht : (0 : ℝ) < q ^ (k - 1) * s0 / sl := by positivity
  have ht1 : q ^ (k - 1) * s0 / sl ≤ 1 := by rw [div_le_one hsl]; rw [hdeg]
  have F5 : F.Z k - F.Z (k - 1) = (q ^ (k - 1) * s0 / sl) • (P.v (⟨k - 1, by omega⟩ + 1) - P.v ⟨k - 1, by omega⟩) := by
    rw [F2, F4, smul_smul]; congr 1; field_simp
    abel_nf
  have hfinK : (⟨k - 1, by omega⟩ + 1 : Fin M) = ⟨k, by omega⟩ := by
    have := fin_succ_eq hM3 (k - 1) (by omega)
    rw [← this]; exact Fin.ext (by simp; omega)
  have hV0 : F.Z 0 = P.v ⟨0, by omega⟩ := F1 0 (by omega)
  have hVk1 : F.Z (k - 1) = P.v ⟨k - 1, by omega⟩ := F1 (k - 1) (by omega)
  have hZkV : F.Z k = P.v ⟨k, by omega⟩ := by
    rw [F2, F3, hVk1, hdeg]
  have F7 : F.Z 0 + F.Z k = P.v ⟨k, by omega⟩ + P.v ⟨0, by omega⟩ := by
    rw [hV0, hZkV]; abel
  have hAc : Convex ℝ P.carrier := carrier_convex P
  have hψA : ∀ y ∈ P.carrier, (F.Z 0 + F.Z k) - y ∈ P.carrier := by
    intro y hy
    rw [F7]
    have h := psi_closed hM P ha hside y hy
    have e1 : (Fin.ofNat M k : Fin M) = ⟨k, by omega⟩ := Fin.ext (by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < M)])
    have e2 : (0 : Fin M) = ⟨0, by omega⟩ := Fin.ext rfl
    rw [e1, e2] at h
    exact h
  have hZA : ∀ j ≤ k, F.Z j ∈ P.carrier := by
    intro j hj
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [F1 j hjk]; exact vertex_mem_carrier P _
    · have hjk' : j = k := by omega
      rw [hjk', hZkV]; exact vertex_mem_carrier P _
  have hEA : F.E ∈ P.carrier := by
    have hq1 : 0 < 1 + q ^ k := by positivity
    have : F.E = (1 - 1 / (1 + q ^ k)) • F.Z 0 + (1 / (1 + q ^ k)) • F.Z k := by
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
        rw [FanData.Z_coord0, FanData.Z_coord0, F.zX_zero, F.zX_k]
        have hFq : F.q = q := rfl
        rw [hFq]
        field_simp
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
        rw [FanData.Z_coord1, FanData.Z_coord1, F.zY_zero, F.zY_k]
        have hFq : F.q = q := rfl
        rw [hFq]
        field_simp
        ring
    rw [this]
    have h1 : 0 ≤ 1 - 1 / (1 + q ^ k) := by
      rw [sub_nonneg, div_le_one hq1]; have : 0 < q ^ k := by positivity
      linarith
    exact hAc (hZA 0 (by omega)) (hZA k le_rfl) h1 (by positivity) (by ring)
  have hsideA : ∀ x ∈ P.carrier, ∀ i < k, 0 ≤ cross2 (F.Z (i + 1) - F.Z i) (x - F.Z i) := by
    intro x hx i hi
    by_cases hlast : i + 1 < k
    · have e1 : F.Z (i + 1) = P.v ⟨i + 1, by omega⟩ := F1 (i + 1) hlast
      have e0 : F.Z i = P.v ⟨i, by omega⟩ := F1 i hi
      have hfin : (⟨i + 1, by omega⟩ : Fin M) = ⟨i, by omega⟩ + 1 := fin_succ_eq hM3 i (by omega)
      rw [e1, e0, hfin]
      exact hx ⟨i, by omega⟩
    · have hi' : i = k - 1 := by omega
      subst hi'
      have h5 := F5
      have hc := hx ⟨k - 1, by omega⟩
      have hk' : k - 1 + 1 = k := by omega
      rw [hk', h5, hVk1]
      show 0 ≤ cross2 ((q ^ (k - 1) * s0 / sl) • (P.v (⟨k - 1, by omega⟩ + 1) - P.v ⟨k - 1, by omega⟩)) (x - P.v ⟨k - 1, by omega⟩)
      rw [cross2_smul_left']
      exact mul_nonneg ht.le hc
  exact F.regular_dissection_deg P.carrier hAc hψA hZA hEA hsideA

end SpData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.SpData.poly_regular_deg
