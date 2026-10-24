import Mathlib
import Erdos634.Draft.G3CEqui60n1440

/-!
# Beeson, "No triangle can be cut into seven congruent triangles" (arXiv 1811.09723 v5), Lemma 12 tested on Herdt's equilateral 1440-tiling

NOTE, UNAUDITED.  Credit: Michael Beeson (1811.09723, Lemma 12 and its proof), Herdt (the equilateral 1440-tiling by the tile (5,8,7)),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed (Lemma 12): "Let the equilateral triangle ABC be N-tiled by a tile with sides (a,b,c) and alpha/pi irrational. If gamma = 2 pi / 3 then no tile touches
two different sides of ABC. If gamma = pi / 3 then exactly three tiles touch two different sides of ABC."  The proof of the gamma = pi/3 part
supposes a tile edge PQ with P on AB, Q on AC, shows APQ is similar to the tile, and rules out every case except `x = c`, `lambda = 1`, where
the two tiles at A "form a parallelogram" and PQ is the diagonal "hence not a part of the tiling" (the corner tile itself IS the triangle APQ).

TEST (kernel-checked, `decide +kernel`, on the exact BSP certificate of `G3CEqui60n1440`, `cert_ok`): the tiling is of an equilateral triangle
(sides 806400), by the tile with squared sides `(5 u)^2, (8 u)^2, (7 u)^2`, `u = 3360` (so gamma = pi/3 opposite the side 7, alpha irrational: cos = 11/14);
call a tile *joining* if it has distinct vertices `u, v`, `u` on side `s` and not on `s'`, `v` on `s'` and not on `s`, `s != s'`
(this is the reading in the proof: an edge PQ from one side to another, P, Q not the common corner).  Result: **6 tiles join two sides**, two at each corner
(the corner tile, with its c-edge PQ, and the tile across PQ), NOT the printed "exactly three".
FINDING: the gamma = pi/3 part of Lemma 12 is false as printed (read as "a vertex on each of two sides, off the common corner"); the proof shows
only that every tile edge joining two sides is the c-edge of a corner tile, hence at least 3 and at most 6 tiles join two sides (two per corner).
Consequence for Lemma 13: the count `3(2k-1) - 6 <= N` (already off by the slip recorded in BeesonOther1811A) must allow up to 3 further double counts.
Also: the literal reading "touches two sides" is trivially true of every corner tile (the corner lies on two sides) in the gamma = 2 pi/3 part.
-/

namespace Erdos634.Draft.BeesonOther1811D

open Erdos634.Draft.G3CCert Erdos634.Draft.G3CEqui60n1440

def onLine (P Q v : LP) : Bool := decide (cross P Q v = 0)

def sideLines (T : LT) : List (LP × LP) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]

def vlist (t : LT) : List LP := [t.1, t.2.1, t.2.2]

/-- The tile `t` joins two sides of the triangle `T` (see the module comment). -/
def joins (T t : LT) : Bool :=
  (sideLines T).any fun s => (sideLines T).any fun s' => decide (s ≠ s') &&
    (vlist t).any fun u => (vlist t).any fun v => decide (u ≠ v) &&
      onLine s.1 s.2 u && !onLine s'.1 s'.2 u && onLine s'.1 s'.2 v && !onLine s.1 s.2 v

def joinCount (c : Cert) : ℕ := (c.leaves.filter (joins c.target)).length

/-- The target of the certificate is equilateral: squared sides `806400^2`. -/
theorem target_equilateral :
    d2 cert.target.1 cert.target.2.1 = 806400 ^ 2 ∧ d2 cert.target.2.1 cert.target.2.2 = 806400 ^ 2 ∧
      d2 cert.target.2.2 cert.target.1 = 806400 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The model tile has squared sides `(5u)^2, (8u)^2, (7u)^2` with `u = 3360`: the tile (5,8,7), gamma = pi/3 (49 = 25 + 64 - 40). -/
theorem model_587 :
    d2 cert.model.1 cert.model.2.2 = (5 * 3360) ^ 2 ∧ d2 cert.model.1 cert.model.2.1 = (8 * 3360) ^ 2 ∧
      d2 cert.model.2.1 cert.model.2.2 = (7 * 3360) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **Test of Lemma 12 (gamma = pi/3) on Herdt's 1440-tiling: 6 joining tiles, not 3.** -/
theorem joinCount_1440 : joinCount cert = 6 := by decide +kernel

/-- Printed "exactly three" fails. -/
theorem lemma12_printed_exactly_three_fails : joinCount cert ≠ 3 := by
  rw [joinCount_1440]; decide

/-- The tiling really is a dissection (the certificate checks). -/
theorem tiling_checked : cert.ok = true ∧ cert.leaves.length = 1440 := ⟨cert_ok, cert_len⟩

#print axioms joinCount_1440
#print axioms lemma12_printed_exactly_three_fails
#print axioms model_587

end Erdos634.Draft.BeesonOther1811D
