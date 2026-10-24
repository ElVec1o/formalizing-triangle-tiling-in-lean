import Erdos634.Draft.BeesonL86D
import Erdos634.Draft.BeesonL75A

/-!
# Beeson 1206.1974 v7, Corollary 7.3 (boundary version), unconditional on a real `CongruentDissection`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2, Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Corollary 7.3: isosceles ABC with base AC and base angles beta, N-tiled by a right tile (alpha, beta, pi/2) with sides (a, b, c),
alpha not a rational multiple of pi (or alpha an odd multiple of beta), no relation `j c = u a + v b` (j > 0, u, v >= 0 integers).
Then AC is all c edges and AB, BC have no c edge, or AB, BC are all c edges and AC has none.

`cor73_real` is the printed statement for the irrational branch (`IrrPi alpha`), with no conditional hypothesis: it combines
`BeesonL86.boundary_analogue` (the boundary version of Lemma 7.2 that the printed proof uses; Def 6.1 covers internal segments only)
and `BeesonL75.cornerStep_inputs` (the single-tile corner argument) via `BeesonL73.cor73`.  The rational "odd multiple" branch is NOT covered
(L71Hyp fails there, see BeesonL86 notes).  Model indexing: right angle at model vertex 1, base angle beta = vertex 0, alpha = vertex 2,
target apex = vertex 1, base = side from vertex 2 to vertex 0 (`sideLen D 2` = hypotenuse c).
-/

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.BeesonL73 Erdos634.Draft.BeesonL77 Erdos634.BeesonMap22a
  Erdos634.BeesonFan4 Erdos634.Draft.BeesonFan9 Erdos634.SideWall Erdos634.Draft.BeesonL85 Erdos634.BeesonMap36
  Erdos634.BeesonMap24c Erdos634.Draft.LaczFormal Erdos634.Draft.BeesonL86 Erdos634.BeesonL71 Erdos634.Draft.TheoremPConditional Erdos634.RouteOneCrossing

namespace Erdos634.Draft.BeesonRF18

variable {N : ℕ}

theorem pyth_of_right (D : CongruentDissection N) (hright : D.model.angleAt 1 = Real.pi / 2) :
    sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2 := by
  have h : D.model.angleAt 1 = EuclideanGeometry.angle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) := rfl
  rw [h] at hright
  have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two (D.model.pts 2) (D.model.pts 1) (D.model.pts 0)).2 hright
  unfold sideLen
  have e1 : (1 : Fin 3) + 1 = 2 := by decide
  have e2 : (2 : Fin 3) + 1 = 0 := by decide
  have e0 : (0 : Fin 3) + 1 = 1 := by decide
  simp only [e1, e2, e0]
  rw [dist_comm (D.model.pts 1) (D.model.pts 2)]
  nlinarith [this, dist_comm (D.model.pts 0) (D.model.pts 1)]

theorem cor73_real (D : CongruentDissection N)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hang : D.target.angleAt 0 = D.model.angleAt 0) (hright : D.model.angleAt 1 = Real.pi / 2)
    (hirr2 : IrrPi (D.model.angleAt 2)) (hno : NoRelation D) :
    ((∀ e, OnSide D 2 e → elen D e = sideLen D 2) ∧ (∀ e, OnSide D 0 e → elen D e ≠ sideLen D 2) ∧
      (∀ e, OnSide D 1 e → elen D e ≠ sideLen D 2)) ∨
    ((∀ e, OnSide D 0 e → elen D e = sideLen D 2) ∧ (∀ e, OnSide D 1 e → elen D e = sideLen D 2) ∧
      (∀ e, OnSide D 2 e → elen D e ≠ sideLen D 2)) := by
  have hpy := pyth_of_right D hright
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exfalso
      have h0 : D.target.pts 0 ∈ D.target.carrier := pts_mem_carrier _ 0
      rw [← D.covers] at h0
      simp at h0
    · exact h
  have hr : mA D 1 = Real.pi / 2 := hright
  have hs := mA_sum D
  have hγ : mA D 1 = mA D 0 + mA D 2 := by linarith
  have hαβ0 := hirr_of_irrPi D hirr2 hγ hr
  have hαβ : mA D (1 + 1) ≠ mA D (1 + 2) := fun h => hαβ0 ⟨1, by
    have : mA D 2 = mA D 0 := h
    rw [this]; simp⟩
  have hH : L71Hyp (mA D (1 + 1)) (mA D (1 + 2)) := Or.inl hirr2
  have hB := boundary_analogue hN D 1 hr hαβ hH (c := sideLen D 2) rfl rfl hno
  obtain ⟨hA, hC⟩ := cornerStep_inputs D hpy hiso hang hright hirr2
  exact cor73 D (sideLen D 2) hB hA hC

end Erdos634.Draft.BeesonRF18

#print axioms Erdos634.Draft.BeesonRF18.pyth_of_right
#print axioms Erdos634.Draft.BeesonRF18.cor73_real
