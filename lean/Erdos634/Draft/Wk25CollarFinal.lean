import Mathlib
import Erdos634.Draft.Wk25LeftCollar
import Erdos634.Draft.Wk25DartLemma3

/-!
# `LeftCollar` derived from the signed-area field `SimplePoly.ccw`; `lemma3_nc_print_ccw` without the collar hypothesis

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

Closes the named blocker (a) of `Wk23ConvexAngleBridge2`: the hypothesis `LeftCollar` of `lemma3_nc_print_ccw` followed from nothing in the corpus; it now follows from
the positive signed area `0 < ∑ (x_i y_{i+1} - x_{i+1} y_i)` (the field `SimplePoly.ccw`) of a simple loop with injective vertices:
`Wk25ShoeW01.W01_of_shoe_pos` (Jordan-type orientation fact, by ear/diagonal induction) and `Wk25LeftCollar.leftCollar_of_W01` (`wind_jump`).

* `leftCollar_of_area`, `leftCollar_of_ccw`: for every vertex `v j`, `LeftCollar (loopRegion P) (v j) (v (j+1) - v j)`;
* `lemma3_nc_print_area`: `lemma3_nc_print_ccw` with `hccw` replaced by `0 < shoe P.v`;
* witnesses on the dart: all four collars are derived from `0 < shoe` (the reflex vertex included), the reversed (clockwise) loop has `shoe < 0`, and
  `dart_area_balance` applies `lemma3_nc_print_area` with no collar hypothesis.
-/

namespace Erdos634.Draft.Wk25CollarFinal

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990Loc
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk25Shoe Erdos634.Draft.Wk25W01Aux Erdos634.Draft.Wk25ShoeW01
open Erdos634.Draft.Wk25LeftCollar Erdos634.Draft.Wk23ConvexAngleBridge2
open Erdos634.Laczkovich.L1990A (Balance)
open Erdos634.Laczkovich.L1990F5 (SlopeIn)
open Erdos634.Laczkovich.L1990F3 (absc)

theorem leftCollar_of_area {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n) (hinj : Function.Injective P.v) (harea : 0 < shoe P.v) (j : Fin n) :
    LeftCollar (loopRegion P) (P.v j) (P.v (j + 1) - P.v j) :=
  leftCollar_of_W01 hn P hinj (W01_of_shoe_pos hn P hinj harea) j

/-- **The blocker (a):** `LeftCollar` from the field `SimplePoly.ccw`. -/
theorem leftCollar_of_ccw {n : ℕ} [NeZero n] (S : Erdos634.Draft.LaczFormal4.SimplePoly n) (hinj : Function.Injective S.v) (j : Fin n) :
    LeftCollar (loopRegion (Erdos634.Draft.LaczFormal4E.SimplePoly.toLoop S)) (S.v j) (S.v (j + 1) - S.v j) := by
  have harea : 0 < shoe (Erdos634.Draft.LaczFormal4E.SimplePoly.toLoop S).v := by
    have h := S.ccw
    unfold shoe cc
    exact h
  exact leftCollar_of_area S.three_le (Erdos634.Draft.LaczFormal4E.SimplePoly.toLoop S) hinj harea j

theorem lemma3_nc_print_area {N : ℕ} (R : RegionDissection N) {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n)
    (hinj : Function.Injective P.v) (hreg : R.region = loopRegion P)
    (hcorner : ∀ i : Fin n, oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (F : Subfield ℝ) (hF : ∀ i, SlopeIn F (R.tile i)) {x1 : ℝ}
    (harea : 0 < shoe P.v)
    (hconv : ∀ j : Fin n, P.v j 0 = x1 → 0 < oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)))
    (hVS : ∀ j : Fin n, P.v j 0 = x1 → ∀ y1 y2 : ℝ, y1 < P.v j 1 → P.v j 1 < y2 → ∃ t, y1 < t ∧ t < y2 ∧ mkPt x1 t ∈ interior R.region)
    (hx1 : x1 ∈ absc R) (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z) :
    Balance F (absc R) x1 :=
  lemma3_nc_print_ccw R hn P hinj hreg hcorner F hF
    (fun j _ => by rw [hreg]; exact leftCollar_of_area hn P hinj harea j) hconv hVS hx1 hlo hhi

/-! ## the dart -/

open Erdos634.Draft.Wk25DartLoop Erdos634.Draft.Wk25DartLemma3 Erdos634.Draft.Wk23Lemma3NCWit

theorem dart_area : 0 < shoe dartLoop.v := by
  have h := dart_shoelace
  unfold shoe cc
  exact h

/-- the winding values of the dart are `{0,1}`, derived from the positive area. -/
theorem dart_W01 : W01 dartLoop.v := W01_of_shoe_pos (by norm_num) dartLoop dv_inj dart_area

/-- all four collars of the dart, derived (the reflex vertex `R = v 1` included). -/
theorem dart_collars (j : Fin 4) : LeftCollar Zd (dartLoop.v j) (dartLoop.v (j + 1) - dartLoop.v j) := by
  have := leftCollar_of_area (by norm_num) dartLoop dv_inj dart_area j
  rwa [loopRegion_dart] at this

/-- the clockwise loop has negative area: the hypothesis `0 < shoe` really selects the orientation. -/
theorem dart_rev_area_neg : shoe (revLoop dartLoop).v < 0 := by
  have e : shoe (revLoop dartLoop).v = - shoe dartLoop.v := shoe_rev dartLoop.v
  have := dart_area
  linarith

/-- **`lemma3_nc_print_area` on the dart, with no collar hypothesis.** -/
theorem dart_area_balance : Balance ⊤ (absc Dd) 1 :=
  lemma3_nc_print_area Dd (by norm_num) dartLoop dv_inj dart_hreg dart_corner ⊤ (fun _ _ _ _ => Subfield.mem_top _)
    dart_area dart_hconv dart_hVS hx1 hlo hhi

end Erdos634.Draft.Wk25CollarFinal

#print axioms Erdos634.Draft.Wk25CollarFinal.leftCollar_of_area
#print axioms Erdos634.Draft.Wk25CollarFinal.leftCollar_of_ccw
#print axioms Erdos634.Draft.Wk25CollarFinal.lemma3_nc_print_area
#print axioms Erdos634.Draft.Wk25CollarFinal.dart_W01
#print axioms Erdos634.Draft.Wk25CollarFinal.dart_collars
#print axioms Erdos634.Draft.Wk25CollarFinal.dart_rev_area_neg
#print axioms Erdos634.Draft.Wk25CollarFinal.dart_area_balance
