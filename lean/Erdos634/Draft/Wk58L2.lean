import Erdos634.Draft.Wk58L

/-!
# Wk58L2: `cover_A`, the polygon-free cover `A = (Q_1 u Pi) u Q_2` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, Fig. 1); see `Wk58L` for what is ours.

`FanData.cover_A`: hypotheses (all about the SET `A`, none about a polygon): convex; closed under `y |-> S - y`; contains `Z_0, ..., Z_k, E`; every `x in A` is on the inner side of the lines
`Z_i Z_{i+1}` (`i < k`) and of the two edge lines `Z_k + R x_c`, `(S - Z_k) + R x_c` of the parallelogram; plus the data of `assemble_regular`.  Conclusion: `A` is the union of the two fans and the parallelogram.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem C0_eq (S : Plane) (m : ℕ) (xc : Plane) (hS : S = F.Z 0 + F.Z k + (m : ℝ) • xc) :
    F.x * (S 1 - 2 * F.E 1) - F.y * (S 0 - 2 * F.E 0) = (m : ℝ) * (F.x * xc 1 - F.y * xc 0) := by
  have e0 := congrArg (fun z : Plane => z 0) hS
  have e1 := congrArg (fun z : Plane => z 1) hS
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z_coord0, Z_coord1, zX_zero, zY_zero, zX_k, zY_k] at e0 e1
  rw [e0, e1]
  ring

theorem cx_neg {p : ℕ} (hp : 1 ≤ p) {xa xc : Plane} (hK : 0 < cross2 xa xc)
    (hP : F.Z k = F.Z 0 + (p : ℝ) • xa) : F.x * xc 1 - F.y * xc 0 < 0 := by
  have hpR : (0 : ℝ) < p := by have : (1 : ℝ) ≤ p := by exact_mod_cast hp
                               linarith
  have h0 := congrArg (fun z : Plane => z 0) hP
  have h1 := congrArg (fun z : Plane => z 1) hP
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Z_coord0, Z_coord1, zX_zero, zY_zero, zX_k, zY_k] at h0 h1
  have hq1 : 0 < F.q ^ k + 1 := by have := F.hq; positivity
  have key : (p : ℝ) * cross2 xa xc = -(F.q ^ k + 1) * (F.x * xc 1 - F.y * xc 0) := by
    unfold cross2
    linear_combination (-(xc 1)) * h0 + (xc 0) * h1
  have hpos : 0 < (p : ℝ) * cross2 xa xc := mul_pos hpR hK
  rw [key] at hpos
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hq1.le hcon]

end FanData

end Erdos634.Draft.Wk58
