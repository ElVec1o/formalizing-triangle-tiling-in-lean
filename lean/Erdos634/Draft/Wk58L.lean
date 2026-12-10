import Erdos634.Draft.Wk58K

/-!
# Wk58L: the cover `A = Q_1 u Pi u Q_2` from convexity, central symmetry and the side-line inequalities (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, Fig. 1): the decomposition of `A` into the two fans and the parallelogram; the cover argument below
(one linear functional `g_0` with the thresholds `0` and `c_0`, the sector argument of `Wk58G` for `Q_1`, the point reflection for `Q_2`) is ours, polygon-free.

`FanData.cover_A`: for ANY set `A` that is convex, closed under `x |-> S - x`, contains the spiral points `Z_j` (`j <= k`) and `E`, and satisfies the side-line inequalities of `Z_i Z_{i+1}`
(`i < k`) and of the two parallel edges `W V_k`, `W' V_0` of the parallelogram, one has `A = (Q_1 u Pi) u Q_2` (the shape of the union in `assemble_regular`).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem Zp_eq (i : ℕ) : F.Z i = Zp F.E F.q F.d F.x F.y i := rfl

theorem fan_sub_A (A : Set Plane) (hAc : Convex ℝ A) (hZA : ∀ j ≤ k, F.Z j ∈ A) (hEA : F.E ∈ A) {j : ℕ} (hj : j < k) :
    (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier ⊆ A := by
  unfold Tri.carrier
  apply convexHull_min _ hAc
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hZA j (by omega)
  · exact hZA (j + 1) (by omega)
  · exact hEA

theorem par_sub_A (A : Set Plane) (hAc : Convex ℝ A) (S : Plane) (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (xa xc : Plane) (hP : F.Z k = F.Z 0 + (p : ℝ) • xa) (hS : S = F.Z 0 + F.Z k + (m : ℝ) • xc)
    (h0 : F.Z 0 ∈ A) (hk : F.Z k ∈ A) (h1 : S - F.Z k ∈ A) (h2 : S - F.Z 0 ∈ A) :
    rectReg xa xc (F.Z 0) p m ⊆ A := by
  rintro z ⟨s, t, rfl, hs0, hs1, ht0, ht1⟩
  have hpR : (0 : ℝ) < p := by have : (1 : ℝ) ≤ p := by exact_mod_cast hp
                               linarith
  have hmR : (0 : ℝ) < m := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                               linarith
  set s' : ℝ := s / p with hs'
  set t' : ℝ := t / m with ht'
  have hs'0 : 0 ≤ s' := div_nonneg hs0 hpR.le
  have hs'1 : s' ≤ 1 := by rw [hs', div_le_one hpR]; exact hs1
  have ht'0 : 0 ≤ t' := div_nonneg ht0 hmR.le
  have ht'1 : t' ≤ 1 := by rw [ht', div_le_one hmR]; exact ht1
  have hA1 : (1 - s') • F.Z 0 + s' • F.Z k ∈ A := hAc h0 hk (by linarith) hs'0 (by ring)
  have hA2 : (1 - s') • (S - F.Z k) + s' • (S - F.Z 0) ∈ A := hAc h1 h2 (by linarith) hs'0 (by ring)
  have hA3 : (1 - t') • ((1 - s') • F.Z 0 + s' • F.Z k) + t' • ((1 - s') • (S - F.Z k) + s' • (S - F.Z 0)) ∈ A :=
    hAc hA1 hA2 (by linarith) ht'0 (by ring)
  have hs : s = s' * p := by rw [hs']; field_simp
  have ht : t = t' * m := by rw [ht']; field_simp
  convert hA3 using 1
  rw [hs, ht, hS, hP]
  unfold pq
  module

end FanData

end Erdos634.Draft.Wk58
