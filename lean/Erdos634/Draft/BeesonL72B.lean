import Erdos634.Draft.BeesonL71D

/-!
# Beeson 1206.1974 v7, Lemma 7.2: two left-maximal internal segments on one ray ending at `Q` coincide (union lemma, collinear case)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2: in-degree of `Gamma_c` at most 1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`left_max_unique`: if `PQ` and `P'Q` are both left-maximal internal segments and `P'` lies on the ray from `Q` through `P` (`P' - Q = t (P - Q)`, `t > 0`),
then `P' = P`: otherwise the shorter one is extended past its start by the longer one, contradicting left-maximality.  This is the collinear case of the
in-degree bound for `LinkC` (a link is in particular `InternalSeg` and `LeftMax`).
-/

namespace Erdos634.Draft.BeesonL71

open Erdos634.Geometry

variable {N : ℕ}

theorem left_max_unique (D : Dissection N) {P P' Q : Plane} (h1 : InternalSeg D P Q) (h2 : InternalSeg D P' Q)
    (hl1 : LeftMax D P Q) (hl2 : LeftMax D P' Q) {t : ℝ} (ht : 0 < t) (hray : P' = Q + t • (P - Q)) : P' = P := by
  rcases lt_trichotomy t 1 with h | h | h
  · exfalso
    apply hl2
    refine ⟨P, h1, t, 1 - t, ht, by linarith, by ring, ?_⟩
    rw [hray]; module
  · rw [hray, h]; simp
  · exfalso
    apply hl1
    have hb : 0 < 1 - 1 / t := by
      have : 1 / t < 1 := (div_lt_one ht).mpr h
      linarith
    refine ⟨P', h2, 1 / t, 1 - 1 / t, by positivity, hb, by ring, ?_⟩
    rw [hray]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.left_max_unique
