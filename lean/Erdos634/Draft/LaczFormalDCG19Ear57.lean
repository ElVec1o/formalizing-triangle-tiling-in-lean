-- Draft/LaczFormalDCG19Ear57.lean -- STEP E3 (outside): `twP_out`: the triangle winding number vanishes at every point strictly on the wrong side of some edge of a ccw triangle
--   (`wind_zero_of_halfplane` for the line through u parallel to u v, shifted toward z).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear56

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (wind turnSum angStep sideFn wind_zero_of_halfplane)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

theorem sf_eq (u v y : Plane) : ((tC y - tC u) / (tC v - tC u)).im * Complex.normSq (tC v - tC u) = oriP u v y := by
  have := oriP_eq_crs u v y
  by_cases hc : Complex.normSq (tC v - tC u) = 0
  · have h0 : tC v - tC u = 0 := Complex.normSq_eq_zero.mp hc
    rw [h0]
    have h1 : v = u := by
      have : tC v = tC u := sub_eq_zero.mp h0
      exact (Erdos634.Draft.LaczFormal.WN.toC.injective this)
    subst h1; unfold oriP; simp
  · rw [Complex.div_im]
    simp only [Complex.sub_re, Complex.sub_im, toC_re, toC_im] at *
    unfold oriP
    field_simp

theorem twP_out_aux (u v w z : Plane) (hA : 0 < oriP u v w) (h : oriP u v z < 0) : twP u v w z = 0 := by
  have hne : tC v - tC u ≠ 0 := by
    intro h0
    have : v = u := Erdos634.Draft.LaczFormal.WN.toC.injective (sub_eq_zero.mp h0)
    subst this; unfold oriP at hA; simp at hA
  set e := tC v - tC u with he
  set N := Complex.normSq e with hN
  have hNpos : 0 < N := Complex.normSq_pos.mpr hne
  set δ : ℝ := - oriP u v z / N with hδ
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos (by linarith) hNpos
  set a : ℂ := tC u - (δ : ℂ) * Complex.I * e with ha
  have hsf : ∀ y : Plane, sideFn a e (tC y) = oriP u v y / N + δ := by
    intro y
    unfold sideFn
    have : (tC y - a) / e = (tC y - tC u) / e + (δ : ℂ) * Complex.I := by
      rw [ha]; field_simp; ring
    rw [this, Complex.add_im]
    have h1 := sf_eq u v y
    have : ((tC y - tC u) / e).im = oriP u v y / N := by
      rw [eq_div_iff hNpos.ne']; exact h1
    rw [this]; simp
  rw [twP_eq_wind]
  apply wind_zero_of_halfplane _ a e hne
  · intro i
    fin_cases i
    · show 0 < sideFn a e (tC u)
      rw [show tC u = tC u from rfl]
      have := hsf u
      rw [this, oriP_self_left]; simpa using hδpos
    · show 0 < sideFn a e (tC v)
      rw [hsf v, oriP_self_right]; simpa using hδpos
    · show 0 < sideFn a e (tC w)
      rw [hsf w]; have : 0 < oriP u v w / N := div_pos hA hNpos
      linarith
  · rw [hsf z, hδ]; field_simp; linarith

theorem twP_out (u v w z : Plane) (hA : 0 < oriP u v w)
    (h : oriP u v z < 0 ∨ oriP v w z < 0 ∨ oriP w u z < 0) : twP u v w z = 0 := by
  have c1 : 0 < oriP v w u := by rw [oriP_cyc]; exact hA
  have c2 : 0 < oriP w u v := by rw [oriP_cyc, oriP_cyc]; exact hA
  rcases h with h | h | h
  · exact twP_out_aux u v w z hA h
  · rw [← twP_cyc u v w z]; exact twP_out_aux v w u z c1 h
  · rw [← twP_cyc u v w z, ← twP_cyc v w u z]; exact twP_out_aux w u v z c2 h

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.twP_out
