import Erdos634.Draft.Wk58R4

/-!
# Wk58R5: the carrier of the polygon satisfies the abstract hypotheses of `regular_dissection_fan` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, Fig. 1).

`poly_regular` (case `a_k > q^{k-1} a_1`, i.e. `m >= 1`): for `P : ConvPoly M`, `M = 2k`, equiangular with `side i = side (i + k)`, spiral data `D`, and naturals `n0, p, m` with
`p q = (1 + q^k) n0` and `m s_0 = (s_{k-1} - q^{k-1} s_0) n0`, the fan data `F` of `D` has a `RegularPQ` congruent region dissection of exactly `P.carrier` with model `F.M0`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36 Erdos634.Draft.Wk35 Erdos634.Laczkovich9z3 Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.Wk58

namespace SpData
variable {M k : ℕ} [NeZero M] {hM : M = 2 * k} {hk : 2 ≤ k} {P : ConvPoly M} {q : ℝ}

theorem poly_regular (hk4 : 4 ≤ k) (ha : ∀ i, P.angle i = P.angle 0) (hside : ∀ i, P.side i = P.side (i + Fin.ofNat M k))
    (D : SpData hM hk P q) (hq : 0 < q) (n0 : ℕ) (hn0 : 1 ≤ n0) (nn : ℕ → ℕ) (hnn : ∀ i < k, (nn i : ℝ) = q ^ i * n0)
    (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (hpq : (p : ℝ) * q = (1 + q ^ k) * n0)
    (hmreal : (m : ℝ) * P.side ⟨0, by omega⟩ = (P.side ⟨k - 1, by omega⟩ - q ^ (k - 1) * P.side ⟨0, by omega⟩) * n0)
    (hbd : q ^ (k - 1) * P.side ⟨0, by omega⟩ ≤ P.side ⟨k - 1, by omega⟩) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = (D.fan hq n0 hn0 nn hnn).M0 ∧ C.region = P.carrier ∧ RegularPQ C := by
  have hk1 : 1 ≤ k := by omega
  have hM3 : 3 ≤ M := P.three_le
  set F := D.fan hq n0 hn0 nn hnn with hF
  have hn0R : (0 : ℝ) < n0 := by exact_mod_cast hn0
  have hs0 := Erdos634.Laczkovich9z3.side_pos P ⟨0, by omega⟩
  have hsl := Erdos634.Laczkovich9z3.side_pos P ⟨k - 1, by omega⟩
  set s0 := P.side ⟨0, by omega⟩ with hs0def
  set sl := P.side ⟨k - 1, by omega⟩ with hsldef
  set θ : ℝ := ((k - 1 : ℕ) : ℝ) * (Real.pi / k) with hθ
  set ru := rotu D.u0 D.u1 θ with hru
  have hmsc : (m : ℝ) * (s0 / n0) = sl - q ^ (k - 1) * s0 := by
    field_simp
    linarith [hmreal]
  -- vector facts
  have F1 : ∀ j (hj : j < k), F.Z j = P.v ⟨j, by omega⟩ := fun j hj => D.fan_Z_lt hq n0 hn0 nn hnn hj
  have F2 : F.Z k = F.Z (k - 1) + (q ^ (k - 1) * s0) • ru := D.fan_Zk hq n0 hn0 nn hnn hk1
  have F3 : P.v ⟨k, by omega⟩ = P.v ⟨k - 1, by omega⟩ + sl • ru := D.V_k_eq hk1
  have F4 : P.v (⟨k - 1, by omega⟩ + 1) - P.v ⟨k - 1, by omega⟩ = sl • ru := D.edge_vec (k - 1) (by omega)
  have F6 : F.xc = (s0 / n0) • ru := D.fan_xc hq n0 hn0 nn hnn hk1
  have ht : (0 : ℝ) < q ^ (k - 1) * s0 / sl := by positivity
  have ht1 : q ^ (k - 1) * s0 / sl ≤ 1 := by rw [div_le_one hsl]; exact hbd
  have F5 : F.Z k - F.Z (k - 1) = (q ^ (k - 1) * s0 / sl) • (P.v (⟨k - 1, by omega⟩ + 1) - P.v ⟨k - 1, by omega⟩) := by
    rw [F2, F4, smul_smul]; congr 1; field_simp
    abel_nf
  have hfinK : (⟨k - 1, by omega⟩ + 1 : Fin M) = ⟨k, by omega⟩ := by
    have := fin_succ_eq hM3 (k - 1) (by omega)
    rw [← this]; exact Fin.ext (by simp; omega)
  have hV0 : F.Z 0 = P.v ⟨0, by omega⟩ := F1 0 (by omega)
  have hVk1 : F.Z (k - 1) = P.v ⟨k - 1, by omega⟩ := F1 (k - 1) (by omega)
  -- the centre
  have F7 : F.Z 0 + F.Z k + (m : ℝ) • F.xc = P.v ⟨k, by omega⟩ + P.v ⟨0, by omega⟩ := by
    have e : (m : ℝ) • ((s0 / n0) • ru) = (sl - q ^ (k - 1) * s0) • ru := by rw [smul_smul, hmsc]
    rw [F6, F2, hV0, hVk1, F3, e]
    module
  have hAc : Convex ℝ P.carrier := carrier_convex P
  have hψA : ∀ y ∈ P.carrier, (F.Z 0 + F.Z k + (m : ℝ) • F.xc) - y ∈ P.carrier := by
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
      rw [hjk']
      have : F.Z k = (1 - q ^ (k - 1) * s0 / sl) • P.v ⟨k - 1, by omega⟩ + (q ^ (k - 1) * s0 / sl) • P.v ⟨k, by omega⟩ := by
        have h5 := F5
        rw [hfinK] at h5
        rw [hVk1] at h5
        have : F.Z k = F.Z (k - 1) + (q ^ (k - 1) * s0 / sl) • (P.v ⟨k, by omega⟩ - P.v ⟨k - 1, by omega⟩) := by
          rw [← h5, hVk1]; abel
        rw [this, hVk1]; module
      rw [this]
      exact hAc (vertex_mem_carrier P _) (vertex_mem_carrier P _) (by linarith) ht.le (by ring)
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
  have hedge1 : ∀ x ∈ P.carrier, 0 ≤ cross2 F.xc (x - F.Z k) := by
    intro x hx
    have hc := hx ⟨k - 1, by omega⟩
    have e : F.xc = (s0 / (n0 * sl)) • (P.v (⟨k - 1, by omega⟩ + 1) - P.v ⟨k - 1, by omega⟩) := by
      rw [F6, F4, smul_smul]; congr 1; field_simp
    have hxk : x - F.Z k = (x - P.v ⟨k - 1, by omega⟩) - (q ^ (k - 1) * s0 / sl) • (P.v (⟨k - 1, by omega⟩ + 1) - P.v ⟨k - 1, by omega⟩) := by
      have h5 := F5
      rw [hVk1] at h5
      have : F.Z k = P.v ⟨k - 1, by omega⟩ + (q ^ (k - 1) * s0 / sl) • (P.v (⟨k - 1, by omega⟩ + 1) - P.v ⟨k - 1, by omega⟩) := by
        rw [← h5]; abel
      rw [this]; abel
    rw [e, hxk]
    set ee := P.v (⟨k - 1, by omega⟩ + 1) - P.v ⟨k - 1, by omega⟩ with hee
    have : cross2 ((s0 / (n0 * sl)) • ee) ((x - P.v ⟨k - 1, by omega⟩) - (q ^ (k - 1) * s0 / sl) • ee) =
        (s0 / (n0 * sl)) * cross2 ee (x - P.v ⟨k - 1, by omega⟩) := by
      unfold cross2; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [this]
    have hcc : 0 ≤ cross2 ee (x - P.v ⟨k - 1, by omega⟩) := hc
    have : 0 < s0 / (n0 * sl) := by positivity
    exact mul_nonneg this.le hcc
  have hedge2 : ∀ x ∈ P.carrier, 0 ≤ cross2 (-F.xc) (x - ((F.Z 0 + F.Z k + (m : ℝ) • F.xc) - F.Z k)) := by
    intro x hx
    have h := hedge1 _ (hψA x hx)
    have e : cross2 (-F.xc) (x - ((F.Z 0 + F.Z k + (m : ℝ) • F.xc) - F.Z k)) =
        cross2 F.xc ((F.Z 0 + F.Z k + (m : ℝ) • F.xc) - x - F.Z k) := by
      unfold cross2; simp only [PiLp.neg_apply, PiLp.sub_apply]; ring
    rw [e]; exact h
  exact F.regular_dissection_fan hk1 P.carrier hAc p m hp hm hpq hψA hZA hEA hsideA hedge1 hedge2

end SpData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.SpData.poly_regular
