import Erdos634.Draft.Wk58R3
import Erdos634.Draft.LaczFormalIVcRatBr7a

/-!
# Wk58R4: the polygon's `FanData` and its vector identities (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, Fig. 1).

`SpData.fan`: the `FanData k` of a polygon with spiral data (`E`, `q`, `d = pi/k`, `z_0 = (x, y)`, naturals `n0`, `nn`).
* `fan_Z_lt`: `Z_j = V_j` for `j < k`;  `fan_Zk`: `Z_k = Z_{k-1} + (q^{k-1} s_0) rotu((k-1) d)`;  `fan_xc`: `x_c = (s_0 / n0) rotu((k-1) d)`;
* `fan_S`: with `m s_0 = (s_{k-1} - q^{k-1} s_0) n0`: `Z_0 + Z_k + m x_c = V_0 + V_k`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36 Erdos634.Draft.Wk35 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk58

namespace SpData
variable {M k : ℕ} [NeZero M] {hM : M = 2 * k} {hk : 2 ≤ k} {P : ConvPoly M} {q : ℝ}

/-- the fan data of a polygon. -/
noncomputable def fan (D : SpData hM hk P q) (hq : 0 < q) (n0 : ℕ) (hn0 : 1 ≤ n0) (nn : ℕ → ℕ)
    (hnn : ∀ i < k, (nn i : ℝ) = q ^ i * n0) : FanData k where
  E := D.E
  q := q
  d := Real.pi / k
  x := D.x
  y := D.y
  n0 := n0
  hq := hq
  hd0 := by have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            exact div_pos Real.pi_pos this
  hd1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  hz := D.hxy
  hkd := by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
  hn0 := hn0
  nn := nn
  hnn := hnn

variable (D : SpData hM hk P q) (hq : 0 < q) (n0 : ℕ) (hn0 : 1 ≤ n0) (nn : ℕ → ℕ) (hnn : ∀ i < k, (nn i : ℝ) = q ^ i * n0)

theorem fan_Z_lt {j : ℕ} (hj : j < k) : (D.fan hq n0 hn0 nn hnn).Z j = P.v ⟨j, by omega⟩ := by
  rw [D.hV j hj]; rfl

theorem fan_Zk (hk1 : 1 ≤ k) :
    (D.fan hq n0 hn0 nn hnn).Z k = (D.fan hq n0 hn0 nn hnn).Z (k - 1) +
      (q ^ (k - 1) * P.side ⟨0, by omega⟩) • rotu D.u0 D.u1 (((k - 1 : ℕ) : ℝ) * (Real.pi / k)) := by
  have h := D.Z_step (k - 1)
  have hk' : k - 1 + 1 = k := by omega
  rw [hk'] at h
  show Zp D.E q (Real.pi / k) D.x D.y k = Zp D.E q (Real.pi / k) D.x D.y (k - 1) + _
  rw [← h]; abel

theorem fan_xc (hk1 : 1 ≤ k) :
    (D.fan hq n0 hn0 nn hnn).xc = (P.side ⟨0, by omega⟩ / n0) • rotu D.u0 D.u1 (((k - 1 : ℕ) : ℝ) * (Real.pi / k)) := by
  have hn0R : (0 : ℝ) < n0 := by exact_mod_cast hn0
  have h1 := D.Z_step 0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul] at h1
  have hu0 : (D.fan hq n0 hn0 nn hnn).u0 = (P.side ⟨0, by omega⟩ / n0) • mkPt D.u0 D.u1 := by
    unfold FanData.u0 FanData.Z
    show (1 / (n0 : ℝ)) • (Zp D.E q (Real.pi / k) D.x D.y 1 - Zp D.E q (Real.pi / k) D.x D.y 0) = _
    have h1' : Zp D.E q (Real.pi / k) D.x D.y (0 + 1) - Zp D.E q (Real.pi / k) D.x D.y 0 = P.side ⟨0, by omega⟩ • rotu D.u0 D.u1 0 := by
      simpa using h1
    have : (0 : ℕ) + 1 = 1 := rfl
    rw [this] at h1'
    rw [h1']
    have hr : rotu D.u0 D.u1 0 = mkPt D.u0 D.u1 := by
      unfold rotu; ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one]
    rw [hr, smul_smul]
    congr 1; field_simp
  unfold FanData.xc
  show rot (Real.cos (((k - 1 : ℕ) : ℝ) * (Real.pi / k))) (Real.sin (((k - 1 : ℕ) : ℝ) * (Real.pi / k))) (D.fan hq n0 hn0 nn hnn).u0 = _
  rw [hu0, rot_smul]
  congr 1

end SpData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.SpData.fan_Zk
#print axioms Erdos634.Draft.Wk58.SpData.fan_xc
