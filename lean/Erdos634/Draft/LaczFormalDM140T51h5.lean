import Mathlib
import Erdos634.Draft.LaczFormalDM140T51h4

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, ingredient E1 (part h5): `SimRD` of a right triangle, Theorem 23 applies

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990) Thm 23; DM 140 (1995) Thm 5.1, case p = 4), Beeson-Zhang.

`thm23_of_right_triangle`: if a triangle `T` with a right angle is dissected into triangles similar to a model (a `SimRD`), then the model has a right
angle or its angles are one of the four triples of `T4pi` (the conclusion of Laczkovich's Theorem 23 for rectangles, `L23ZA.thm23_similar`).
Route: double `T` along its hypotenuse to a rectangle (part h4).  This is the glue the printed proof leaves implicit (THM51_PLAN section 5, item 4).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement Erdos634.CertCoord
open Erdos634.Draft.LaczFormal.Thm21 (pgramSet)
open Erdos634.Draft.LaczFormal.T51h4
open Erdos634.Laczkovich.L23V (T4pi)

namespace Erdos634.Draft.LaczFormal.T51h5

variable {N : ℕ}

theorem thm23_of_right_triangle (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (k : Fin 3)
    (hk : T.angleAt k = Real.pi / 2) :
    (∃ l, D.model.angleAt l = Real.pi / 2) ∨
      ∃ σ : Equiv.Perm (Fin 3), T4pi (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2)) := by
  have hdisj : Disjoint (interior D.region) (interior ((rho (T.pts (k + 1) + T.pts (k + 2))) '' D.region)) := by
    rw [hreg]; exact disjoint_rho T k
  have hkne1 : k ≠ k + 1 := by fin_cases k <;> decide
  have hkne2 : k ≠ k + 2 := by fin_cases k <;> decide
  have hu : T.pts (k + 1) - T.pts k ≠ 0 := sub_ne_zero.mpr (pts_ne T _ _ (Ne.symm hkne1))
  have hw : T.pts (k + 2) - T.pts k ≠ 0 := sub_ne_zero.mpr (pts_ne T _ _ (Ne.symm hkne2))
  have hperp : (T.pts (k + 1) - T.pts k) 0 * (T.pts (k + 2) - T.pts k) 0 +
      (T.pts (k + 1) - T.pts k) 1 * (T.pts (k + 2) - T.pts k) 1 = 0 := by
    have e : T.angleAt k = InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) := rfl
    rw [e] at hk
    have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr hk
    rw [Erdos634.Draft.LaczFormal.T51h1.inner_plane] at this
    exact this
  have hreg2 : (doubleSRD D (T.pts (k + 1) + T.pts (k + 2)) hdisj).region =
      pgramSet (T.pts k) (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) := by
    show D.region ∪ (rho (T.pts (k + 1) + T.pts (k + 2))) '' D.region = _
    rw [hreg]; exact carrier_union_rho T k
  exact Erdos634.Laczkovich.L23ZA.thm23_similar (doubleSRD D (T.pts (k + 1) + T.pts (k + 2)) hdisj)
    (T.pts k) _ _ hu hw hperp hreg2

end Erdos634.Draft.LaczFormal.T51h5

#print axioms Erdos634.Draft.LaczFormal.T51h5.thm23_of_right_triangle
