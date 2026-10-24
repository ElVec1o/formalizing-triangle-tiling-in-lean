-- Draft/LaczFormalDM140T51i5.lean -- Laczkovich (Discrete Math. 140 (1995)) THEOREM 5.4 for SIMILAR pieces:
--   `thm54_similar`: in every dissection of an equilateral triangle into triangles similar to a model (a `SimRD`; angles rational or not, any N), one of the angles of the pieces
--   is pi/3 or 2 pi/3.  Printed proof: a corollary of Thms 4.1 and 5.1; here `thm51_similar_out` (Out = 4.1/5.1 output, or the isosceles right target `Case7`, impossible for
--   the equilateral T).  The congruent special case is `thm54_congruent`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i4

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 (T3 Out)
open Erdos634.Draft.LaczFormal.T51i4 (Case7 thm51_similar_out)

namespace Erdos634.Draft.LaczFormal.T51i5

variable {N : ℕ}

theorem T3_const {w x y z : ℝ} (h : T3 w w w x y z) : x = w ∧ y = w ∧ z = w := by
  unfold T3 at h
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

theorem thm54_similar (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hT : ∀ k, T.angleAt k = Real.pi / 3) :
    ∃ l : Fin 3, D.model.angleAt l = Real.pi / 3 ∨ D.model.angleAt l = 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  rcases thm51_similar_out D T hreg with ⟨σ, ρ, h⟩ | ⟨σ, ρ, -, h7⟩
  · simp only [hT] at h
    set α := D.model.angleAt (σ 0) with hα
    set β := D.model.angleAt (σ 1) with hβ
    set γ := D.model.angleAt (σ 2) with hγ
    have A0 : α = Real.pi / 3 → ∃ l : Fin 3, D.model.angleAt l = Real.pi / 3 ∨ D.model.angleAt l = 2 * Real.pi / 3 :=
      fun e => ⟨σ 0, Or.inl e⟩
    have B0 : β = Real.pi / 3 → ∃ l : Fin 3, D.model.angleAt l = Real.pi / 3 ∨ D.model.angleAt l = 2 * Real.pi / 3 :=
      fun e => ⟨σ 1, Or.inl e⟩
    unfold Out at h
    rcases h with h | ⟨-, h⟩ | ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, -, h | h | h | h | h⟩ | ⟨e, -⟩
    · exact A0 (T3_const h).1
    · exact A0 (T3_const h).1
    · exact A0 e
    · exact A0 (T3_const h).1
    · exact A0 (T3_const h).1
    · exact B0 (T3_const h).1
    · exact A0 (T3_const h).1
    · exact A0 (T3_const h).1
    · exact B0 (T3_const h).1
    · exact ⟨σ 2, Or.inr e⟩
  · exfalso
    simp only [hT] at h7
    have := T3_const h7
    obtain ⟨h1, -, -⟩ := this
    linarith

end Erdos634.Draft.LaczFormal.T51i5

#print axioms Erdos634.Draft.LaczFormal.T51i5.thm54_similar
