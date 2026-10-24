-- Draft/LaczFormalDCG19Ear2.lean -- STEP B1 (continued), bridge to `Plane` and PolyG1's `crossc`: for a positively oriented triangle (u,v,w) the three-edge
--   crossing parity at x is 1 on the strict interior (all orientations > 0) and 0 as soon as one orientation is < 0.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19PolyG1
import Erdos634.Draft.LaczFormalDCG19Ear1

open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.LaczFormal4E

/-- Orientation of `x` w.r.t. the directed edge `a → b` in `Plane` coordinates. -/
def oriP (a b x : Plane) : ℝ := (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)

def toP (p : Plane) : ℝ × ℝ := (p 0, p 1)

theorem crossc_eq (a b x : Plane) : Erdos634.Draft.LaczFormal4.crossc a b x = crossR (toP a) (toP b) (toP x) := rfl

theorem ori_eq (a b x : Plane) : ori (toP a) (toP b) (toP x) = oriP a b x := rfl

/-- Strict interior of a positively oriented triangle has crossing parity 1. -/
theorem tri_par_in (u v w x : Plane) (hA : 0 < oriP u v w) (h1 : 0 < oriP u v x) (h2 : 0 < oriP v w x) (h3 : 0 < oriP w u x) :
    Erdos634.Draft.LaczFormal4.crossc u v x + Erdos634.Draft.LaczFormal4.crossc v w x + Erdos634.Draft.LaczFormal4.crossc w u x = 1 := by
  simp only [crossc_eq]; exact tri_in _ _ _ _ hA h1 h2 h3

/-- Points on the wrong side of an edge of a positively oriented triangle have crossing parity 0. -/
theorem tri_par_out (u v w x : Plane) (hA : 0 < oriP u v w) (h : oriP u v x < 0 ∨ oriP v w x < 0 ∨ oriP w u x < 0) :
    Erdos634.Draft.LaczFormal4.crossc u v x + Erdos634.Draft.LaczFormal4.crossc v w x + Erdos634.Draft.LaczFormal4.crossc w u x = 0 := by
  simp only [crossc_eq]; exact tri_out _ _ _ _ hA h

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.tri_par_in
#print axioms Erdos634.Draft.LaczFormal4E.tri_par_out
