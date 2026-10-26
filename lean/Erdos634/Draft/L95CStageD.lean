import Erdos634.Draft.L95CFig5Br2
import Erdos634.Draft.L95CBeesonHyp
import Erdos634.Draft.L95CFig5Neg
import Erdos634.Draft.LaczFormalL28Beeson
import Erdos634.Draft.LaczFormalL28T4

/-!
# L95C StageD: the closing dichotomy of Theorem 2.4 (fourth triple) for every rational tile (Stage D, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.4, Fig. 5), Beeson (arXiv 1206.2229, Thm 24 and Lemma 52), Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
For a rational tile `R` with `a = a0 c`, `b = (1 - a0^2) c` (`3 alpha + 2 beta = pi`) and `N(a0) = a0^4 - (1 - a0^2)^3`:
* `N(a0) = 0` never occurs (`N_ne_zero`);
* `N > 0`: the printed picture of Fig. 5(1) is a dissection (`fig5_bridge`, from the real-angle picture);
* `N < 0`: the printed picture is NOT a dissection (`L95CFig5Neg.fig5_overlap_angle`, for every real alpha with N(2 sin(alpha/2)) < 0, in particular for the alpha of a rational a0: two pieces overlap), and the construction that does work is Beeson's star at `G`
  (`ratsim_iso_beeson`, Lean-checked in `LaczFormalL28Beeson`; hypothesis `a^4 < b^3 c`, which is `N < 0`).
Stage D asked for a generic real-angle version of Beeson's picture, or a reason it cannot exist: Beeson's star is a union of parallelogram cells `a x b` in an `M x p` frame with `M = lambda a b c`,
`p = a c rho` (`gcd(a, b) = 1`): its closing is an INTEGER cell count, so it is defined only for a rational tile (this is what `ratsim_iso_beeson` states); for a real tile the cell counts do not exist,
and for the real-angle N<0 range the only statement available is the failure of the printed picture (`fig5_overlap_angle`).  So the pair (`fig5_bridge`, `ratsim_iso_beeson`) is the complete, Lean-checked answer for rational `a0`.
-/

namespace Erdos634.L95C.StageD

open Erdos634.Geometry Erdos634.LaczL22 Real

theorem hrel_of (R : RTri) (a0 : ℚ) (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c) :
    R.b * R.c = R.c ^ 2 - R.a ^ 2 := by rw [hA, hB]; ring

theorem hlt_of (R : RTri) (a0 : ℚ) (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c)
    (hN : a0 ^ 4 - (1 - a0 ^ 2) ^ 3 < 0) : R.a ^ 4 < R.b ^ 3 * R.c := by
  have h := mul_neg_of_neg_of_pos hN (pow_pos R.pc 4)
  rw [hA, hB]; nlinarith [h]

/-- The closing dichotomy for rational tiles. -/
theorem stageD_dichotomy (R : RTri) (a0 : ℚ) (ha0 : 0 < a0) (ha1 : a0 < 1)
    (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c) :
    a0 ^ 4 - (1 - a0 ^ 2) ^ 3 ≠ 0 ∧
    (0 < a0 ^ 4 - (1 - a0 ^ 2) ^ 3 → Erdos634.L95C.F5.Thm24Fourth R) ∧
    (a0 ^ 4 - (1 - a0 ^ 2) ^ 3 < 0 →
      R.a ^ 4 < R.b ^ 3 * R.c ∧
      ∀ (T' : Tri), dist (T'.pts 2) (T'.pts 0) = dist (T'.pts 2) (T'.pts 1) →
        cornerAngle (T'.pts 0) (T'.pts 2) (T'.pts 1) = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) →
        ∀ ℓ : ℚ, 0 < ℓ → dist (T'.pts 2) (T'.pts 0) = (ℓ : ℝ) → RatSimDiss R.Δ T'.carrier) := by
  refine ⟨Erdos634.LaczL28.N_ne_zero a0 ha0 ha1, fun hN => Erdos634.L95C.F5.fig5_bridge R a0 ha0 ha1 hA hB hN, fun hN => ?_⟩
  have hlt := hlt_of R a0 hA hB hN
  exact ⟨hlt, fun T' hiso hang ℓ hℓ hd => Erdos634.LaczL28.ratsim_iso_beeson R (hrel_of R a0 hA hB) hlt T' hiso hang ℓ hℓ hd⟩

end Erdos634.L95C.StageD
