import Erdos634.Draft.Wk59B

/-!
# Wk59C: `thm21_exist_v_rev` and `thm21_exist_v_both`: Theorem 2.1 (v) existence, clockwise reading (DCG 48 (2012))

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Thm 2.1 (v)); Beeson, Beeson-Zhang (framework).

Reversed reading (`rev = true` in `Concl5`): `a_n = P.side (s - n - 1)`.  Proof: apply the forward theorem `Wk58.thm21_exist_v_start` to the mirror polygon `mirrorRev P` (start vertex `-s`,
same `alpha, beta, gamma`, same `q`), and reflect the tiling back (`mirrorC`: same model, `RegularPQ` kept).  No other input.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.MirrorGauge Erdos634.TilePlacement

namespace Erdos634.Draft.Wk59

theorem thm21_exist_v_rev {M k : ℕ} [NeZero M] (hM : M = 2 * k) (hk : 4 ≤ k) (P : ConvPoly M) (hrat : RationalPoly P)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β + γ = Real.pi)
    (hang : ∀ i, P.angle i = α + β) (hsym : ∀ i, P.side i = P.side (i + Fin.ofNat M k))
    (q : ℝ) (hq : q = Real.sin α / Real.sin β)
    (s : Fin M) (a : ℕ → ℝ) (ha : ∀ n, a n = P.side (s - Fin.ofNat M n - 1))
    (hgeo : ∀ n, n + 2 < k → a (n + 1) = q * a n) (hbd : q ^ (k - 1) * a 0 ≤ a (k - 1)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ ∧ Concl5 T.C T.P := by
  have hrat' : RationalPoly (mirrorRev P) := by
    intro i j
    rw [mirrorRev_side, mirrorRev_side]; exact hrat _ _
  have hang' : ∀ i, (mirrorRev P).angle i = α + β := fun i => by rw [mirrorRev_angle, hang]
  have hsym' : ∀ i, (mirrorRev P).side i = (mirrorRev P).side (i + Fin.ofNat M k) := by
    intro i
    rw [mirrorRev_side, mirrorRev_side, hsym (-(i + Fin.ofNat M k) - 1)]
    congr 1; abel
  have ha' : ∀ n, a n = (mirrorRev P).side (-s + Fin.ofNat M n) := by
    intro n
    rw [mirrorRev_side, ha n]
    congr 1; abel
  obtain ⟨N, T', hP', hreg, g0, g1, g2, -⟩ :=
    Erdos634.Draft.Wk58.thm21_exist_v_start hM hk (mirrorRev P) hrat' α β γ hα hβ hsum hang' hsym' q hq (-s) a ha' hgeo hbd
  have hR : (mirrorC T'.C).region = P.carrier := by
    rw [mirrorC_region, T'.region_eq, hP', mirrorRev_carrier, Set.image_image]
    simp
  refine ⟨N, ⟨mirrorC T'.C, P, hR⟩, rfl, regularPQ_mirrorC _ hreg, g0, g1, g2, ?_⟩
  refine ⟨k, hM, hk, hrat, fun i => ?_, hsym, q, Or.inl ?_, s, true, a, fun n => ?_, hgeo, hbd⟩
  · show P.angle i = angleAt T'.C.model 0 + angleAt T'.C.model 1
    rw [g0, g1, hang i]
  · show q = Real.sin (angleAt T'.C.model 0) / Real.sin (angleAt T'.C.model 1)
    rw [g0, g1]; exact hq
  · simp [ha n]

/-- Both readings of the print's "in this order" (`rev = false`: counterclockwise from `s`; `rev = true`: clockwise), exactly the `a`-clause of `Concl5`. -/
theorem thm21_exist_v_both {M k : ℕ} [NeZero M] (hM : M = 2 * k) (hk : 4 ≤ k) (P : ConvPoly M) (hrat : RationalPoly P)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β + γ = Real.pi)
    (hang : ∀ i, P.angle i = α + β) (hsym : ∀ i, P.side i = P.side (i + Fin.ofNat M k))
    (q : ℝ) (hq : q = Real.sin α / Real.sin β)
    (s : Fin M) (rev : Bool) (a : ℕ → ℝ)
    (ha : ∀ n, a n = if rev then P.side (s - Fin.ofNat M n - 1) else P.side (s + Fin.ofNat M n))
    (hgeo : ∀ n, n + 2 < k → a (n + 1) = q * a n) (hbd : q ^ (k - 1) * a 0 ≤ a (k - 1)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ ∧ Concl5 T.C T.P := by
  cases rev
  · exact Erdos634.Draft.Wk58.thm21_exist_v_start hM hk P hrat α β γ hα hβ hsum hang hsym q hq s a (fun n => by simpa using ha n) hgeo hbd
  · exact thm21_exist_v_rev hM hk P hrat α β γ hα hβ hsum hang hsym q hq s a (fun n => by simpa using ha n) hgeo hbd

end Erdos634.Draft.Wk59

#print axioms Erdos634.Draft.Wk59.thm21_exist_v_rev
#print axioms Erdos634.Draft.Wk59.thm21_exist_v_both
