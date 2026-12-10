import Erdos634.Draft.Wk58S
import Erdos634.Draft.LaczFormalRG4Geo

/-!
# Wk58S2: `thm21_exist_v_start`: Theorem 2.1 (v) existence for an arbitrary starting vertex (forward reading) (DCG 48 (2012))

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Thm 2.1 (v)); `polyRot` (existing: the polygon with vertex labels shifted by `s`, same carrier).

`Concl5` allows the sequence `a_n = P.side (s + n)` to start at any vertex `s` and, with `rev = true`, to run backwards.  `thm21_exist_v` is the case `s = 0`, `rev = false`.
Here every start `s` is covered (apply `thm21_exist_v` to `polyRot P s` and keep `P` as the polygon of the tiling: same carrier).  The REVERSED reading (`rev = true`) is NOT covered (needs a mirror
lemma for `ConvPoly`, absent from the repo): open atom G9b.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.Wk58

theorem thm21_exist_v_start {M k : ℕ} [NeZero M] (hM : M = 2 * k) (hk : 4 ≤ k) (P : ConvPoly M) (hrat : RationalPoly P)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β + γ = Real.pi)
    (hang : ∀ i, P.angle i = α + β) (hsym : ∀ i, P.side i = P.side (i + Fin.ofNat M k))
    (q : ℝ) (hq : q = Real.sin α / Real.sin β)
    (s : Fin M) (a : ℕ → ℝ) (ha : ∀ n, a n = P.side (s + Fin.ofNat M n))
    (hgeo : ∀ n, n + 2 < k → a (n + 1) = q * a n) (hbd : q ^ (k - 1) * a 0 ≤ a (k - 1)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ ∧ Concl5 T.C T.P := by
  have hrat' : RationalPoly (polyRot P s) := by
    intro i j
    rw [polyRot_side, polyRot_side]; exact hrat _ _
  have hang' : ∀ i, (polyRot P s).angle i = α + β := fun i => by rw [polyRot_angle, hang]
  have hsym' : ∀ i, (polyRot P s).side i = (polyRot P s).side (i + Fin.ofNat M k) := by
    intro i
    rw [polyRot_side, polyRot_side, hsym (i + s)]
    congr 1; abel
  have ha' : ∀ n, a n = (polyRot P s).side (0 + Fin.ofNat M n) := by
    intro n
    rw [polyRot_side, ha n]
    congr 1; abel
  obtain ⟨N, T', hP', hreg, g0, g1, g2, -⟩ := thm21_exist_v hM hk (polyRot P s) hrat' α β γ hα hβ hsum hang' hsym' q hq a ha' hgeo hbd
  have hR : T'.C.region = P.carrier := by rw [T'.region_eq, hP', polyRot_carrier]
  refine ⟨N, ⟨T'.C, P, hR⟩, rfl, hreg, g0, g1, g2, ?_⟩
  refine ⟨k, hM, hk, hrat, fun i => ?_, hsym, q, Or.inl ?_, s, false, a, fun n => ?_, hgeo, hbd⟩
  · show P.angle i = angleAt T'.C.model 0 + angleAt T'.C.model 1
    rw [g0, g1, hang i]
  · show q = Real.sin (angleAt T'.C.model 0) / Real.sin (angleAt T'.C.model 1)
    rw [g0, g1]; exact hq
  · simp [ha n]

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.thm21_exist_v_start
