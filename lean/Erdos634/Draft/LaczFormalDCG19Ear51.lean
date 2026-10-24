-- Draft/LaczFormalDCG19Ear51.lean -- STEP V (plane layer): coordinates of `toC`, and `lexmin_windP`: for a SimpleLoop Q with injective vertices, a lexicographically minimal vertex Q.v i whose ear
--   (Q.v (i-1), Q.v i, Q.v (i+1)) is positively oriented (oriP > 0), the winding number windP takes only the values 0 and +1 off the polygon (orientation sign sigma = +1).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear50
import Erdos634.Draft.LaczFormalDCG19Ear48

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem toC_re (p : Plane) : (Erdos634.Draft.LaczFormal.WN.toC p).re = p 0 := by
  simp [Erdos634.Draft.LaczFormal.WN.toC, Complex.orthonormalBasisOneI]

theorem toC_im (p : Plane) : (Erdos634.Draft.LaczFormal.WN.toC p).im = p 1 := by
  simp [Erdos634.Draft.LaczFormal.WN.toC, Complex.orthonormalBasisOneI]

theorem lexmin_windP {n : ℕ} [NeZero n] (hn : 3 ≤ n) (Q : SimpleLoop n) (hinj : Function.Injective Q.v) (i : Fin n)
    (hlex : ∀ j, (Q.v i) 0 < (Q.v j) 0 ∨ ((Q.v i) 0 = (Q.v j) 0 ∧ (Q.v i) 1 ≤ (Q.v j) 1))
    (hA : 0 < oriP (Q.v (i - 1)) (Q.v i) (Q.v (i + 1))) :
    ∀ z, z ∉ Erdos634.Draft.LaczFormal.WN.edgeSetP Q.v → Erdos634.Draft.LaczFormal.WN.windP Q.v z = 0 ∨ Erdos634.Draft.LaczFormal.WN.windP Q.v z = 1 := by
  open Erdos634.Draft.LaczFormal.WN in
  obtain ⟨σ, hσ, hd⟩ := simple_wind_dichotomy_plane (simplePolyP_of_loop Q) hinj hn
  have hsC := (simplePolyP_iff Q.v).1 (simplePolyP_of_loop Q)
  have hinjC : Function.Injective (fun j => Erdos634.Draft.LaczFormal.WN.toC (Q.v j)) := fun a b h => hinj (Erdos634.Draft.LaczFormal.WN.toC.injective h)
  have hlexC : ∀ j, (Erdos634.Draft.LaczFormal.WN.toC (Q.v i)).re < (Erdos634.Draft.LaczFormal.WN.toC (Q.v j)).re ∨
      ((Erdos634.Draft.LaczFormal.WN.toC (Q.v i)).re = (Erdos634.Draft.LaczFormal.WN.toC (Q.v j)).re ∧
        (Erdos634.Draft.LaczFormal.WN.toC (Q.v i)).im ≤ (Erdos634.Draft.LaczFormal.WN.toC (Q.v j)).im) := by
    intro j; simp only [toC_re, toC_im]; exact hlex j
  have hAC : 0 < Erdos634.Draft.LaczFormal.WN.crs (Erdos634.Draft.LaczFormal.WN.toC (Q.v (i + 1)) - Erdos634.Draft.LaczFormal.WN.toC (Q.v i))
      (Erdos634.Draft.LaczFormal.WN.toC (Q.v (i - 1)) - Erdos634.Draft.LaczFormal.WN.toC (Q.v i)) := by
    unfold Erdos634.Draft.LaczFormal.WN.crs
    simp only [Complex.sub_re, Complex.sub_im, toC_re, toC_im]
    unfold oriP at hA
    nlinarith [hA]
  obtain ⟨z0, hz0, hw0⟩ := Erdos634.Draft.LaczFormal.WN.lexmin_wind _ hsC hinjC hn i hlexC hAC
  have hp0 : Erdos634.Draft.LaczFormal.WN.toC.symm z0 ∉ Erdos634.Draft.LaczFormal.WN.edgeSetP Q.v := by
    rw [Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff, LinearIsometryEquiv.apply_symm_apply]; exact hz0
  have hw1 : Erdos634.Draft.LaczFormal.WN.windP Q.v (Erdos634.Draft.LaczFormal.WN.toC.symm z0) = 1 := by
    unfold Erdos634.Draft.LaczFormal.WN.windP
    rw [LinearIsometryEquiv.apply_symm_apply]; exact hw0
  have hσ1 : σ = 1 := by
    rcases hd _ hp0 with h | h
    · rw [hw1] at h; norm_num at h
    · rw [hw1] at h; exact h.symm
  intro z hz
  rcases hd z hz with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [h, hσ1])

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.lexmin_windP
