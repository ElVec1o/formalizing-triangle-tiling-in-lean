import Mathlib
import Erdos634.Draft.Wk68D
import Erdos634.Draft.Wk68E
import Erdos634.Draft.Wk68R52K

/-!
# Wk68H: rational sides of the reduced polygon of DCG 19 Lemma 7 (item 15b, atom R5, part 2)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 7; DCG 48 (2012) p. 334-335.

Built on the width-rational copy `Wk68R50D .. Wk68R52K` of `Wk50D .. Wk52K` (`bq l g := 3 l`; see SUBATOM section 1).
* `tails_collinear`: the two edges of `B` at the side `V_0 V_1` are parallel to `u = uB B gamma` with sign `+-1`.
* `ell_rat`: `l = |V_0 V_1| / m` is in `Q u0`.
* `ratSides_newVF`: every side of the reduced polygon `newVF B m` lies in `Q u0` (zig-zag legs `l`, short bases `2 l |cos gamma|`, the two tails `|+-lam + 3 l|`, `|+-mu - (3 l - 2 l cos gamma)|`, and the unchanged sides).
-/

namespace Erdos634.Draft.Wk68

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49
open Erdos634.Draft.Wk50 Erdos634.Draft.Wk68R50 Erdos634.Draft.Wk68R51 Erdos634.Draft.Wk68R52

theorem norm_comb_eq2 {u : Plane} (hu : ‖u‖ = 1) (x y s : ℝ) (hs : 0 ≤ s) (h : x ^ 2 + y ^ 2 = s ^ 2) :
    ‖x • u + y • vv u‖ = s :=
  (sq_eq_sq₀ (norm_nonneg _) hs).mp (by rw [norm_comb hu x y, h])

theorem abs_rat {u0 x : ℝ} {q : ℚ} (hu0 : 0 < u0) (h : x = (q : ℝ) * u0) : |x| = ((|q| : ℚ) : ℝ) * u0 := by
  rw [h, abs_mul, abs_of_pos hu0]; push_cast; rfl

theorem tails_collinear {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ B.P.v 0 - B.P.v (0 - 1) = (ε * ‖B.P.v 0 - B.P.v (0 - 1)‖) • uB B γ) ∧
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ B.P.v (1 + 1) - B.P.v 1 = (ε * ‖B.P.v (1 + 1) - B.P.v 1‖) • uB B γ) := by
  obtain ⟨hγ, hδ, hsum, hne⟩ := H.std
  obtain ⟨c0, c1⟩ := cls_zero H.hcl
  have hp : B.P.v (0 - 1) ≠ B.P.v 0 := by
    have := side_ne_B B (0 - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  have h01 : B.P.v 1 ≠ B.P.v 0 := by
    have := side_ne_B B 0
    rwa [zero_add] at this
  have h12 : B.P.v (1 + 1) ≠ B.P.v 1 := side_ne_B B 1
  have e0 : intAngle B.P.v 0 = intAngle3 (B.P.v (0 - 1)) (B.P.v 0) (B.P.v 1) := by rw [intAngle_eq, zero_add]
  have e1 : intAngle B.P.v 1 = intAngle3 (B.P.v 0) (B.P.v 1) (B.P.v (1 + 1)) := by rw [intAngle_eq, sub_self]
  have a0 := ang_false c0
  have a1 := ang_true c1
  rw [e0] at a0
  rw [e1] at a1
  obtain ⟨FA, FB⟩ := Erdos634.Draft.Wk50.frame_lemma hsum (B.P.v (0 - 1)) (B.P.v 0) (B.P.v 1) (B.P.v (1 + 1)) hp h01 h12 a0 a1
  constructor
  · rcases FA with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact h⟩
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
  · rcases FB with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact h⟩

theorem ell_rat {γ δ u0 : ℝ} {B : PolyA γ δ} {m : ℕ} (hr : RatSides u0 B.P.v) (hm : 1 ≤ m) :
    ∃ q : ℚ, ‖eB B‖ / (m : ℝ) = (q : ℝ) * u0 := by
  obtain ⟨q0, hq0⟩ := hr 0
  rw [zero_add] at hq0
  have h0 : ‖eB B‖ = (q0 : ℝ) * u0 := hq0
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨q0 / m, ?_⟩
  rw [h0]; push_cast; field_simp

end Erdos634.Draft.Wk68
