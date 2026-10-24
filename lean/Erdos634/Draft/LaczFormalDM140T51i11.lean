-- Draft/LaczFormalDM140T51i11.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.3, part 1: rationality of the pieces.
--   If `T` has rational angles, is not equilateral and is dissected into pieces similar to a model, then the model angles are rational (the print: "if this is not true then one of
--   (i), (ii), (iv)-(vi) of Theorem 4.1 must hold; each of these cases implies alpha, beta, gamma rational"): `model_rational`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i10
import Erdos634.Draft.LaczFormalDM140T53c

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 (T3 Out)

namespace Erdos634.Draft.LaczFormal.T51i11

def Rt (x : ℝ) : Prop := ∃ q : ℚ, x = q * Real.pi

theorem rt_pi : Rt Real.pi := ⟨1, by simp⟩
theorem rt_add {x y : ℝ} (hx : Rt x) (hy : Rt y) : Rt (x + y) := by
  obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy; exact ⟨p + q, by rw [hp, hq]; push_cast; ring⟩
theorem rt_sub {x y : ℝ} (hx : Rt x) (hy : Rt y) : Rt (x - y) := by
  obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy; exact ⟨p - q, by rw [hp, hq]; push_cast; ring⟩
theorem rt_mul {x : ℝ} (c : ℚ) (hx : Rt x) : Rt (c * x) := by
  obtain ⟨p, hp⟩ := hx; exact ⟨c * p, by rw [hp]; push_cast; ring⟩

theorem rt_eq {x y : ℝ} (h : Rt x) (e : x = y) : Rt y := e ▸ h

theorem rt_T3 {a0 a1 a2 x y z : ℝ} (h : T3 a0 a1 a2 x y z) (h0 : Rt a0) (h1 : Rt a1) (h2 : Rt a2) :
    Rt x ∧ Rt y ∧ Rt z := by
  unfold T3 at h
  rcases h with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
    subst_vars <;> exact ⟨by assumption, by assumption, by assumption⟩

/-- `T3` with three equal target angles: all of them are that angle. -/
theorem T3_eq {a0 a1 a2 x : ℝ} (h : T3 a0 a1 a2 x x x) : a0 = x ∧ a1 = x ∧ a2 = x := by
  unfold T3 at h
  rcases h with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;> exact ⟨e0, e1, e2⟩

theorem rt_of_out {α β γ a0 a1 a2 : ℝ} (hs : α + β + γ = Real.pi) (h0 : Rt a0) (h1 : Rt a1) (h2 : Rt a2)
    (hne : ¬ (a0 = Real.pi / 3 ∧ a1 = Real.pi / 3 ∧ a2 = Real.pi / 3)) (h : Out α β γ a0 a1 a2) :
    Rt α ∧ Rt β ∧ Rt γ := by
  have hpi := rt_pi
  have fromA : Rt α → Rt γ → Rt α ∧ Rt β ∧ Rt γ := fun ha hg =>
    ⟨ha, rt_eq (rt_sub (rt_sub hpi ha) hg) (by linarith), hg⟩
  have fromAB : Rt α → Rt β → Rt α ∧ Rt β ∧ Rt γ := fun ha hb =>
    ⟨ha, hb, rt_eq (rt_sub (rt_sub hpi ha) hb) (by linarith)⟩
  have h2x : ∀ x : ℝ, Rt (2 * x) → Rt x := fun x hx => rt_eq (rt_mul (1 / 2 : ℚ) hx) (by push_cast; ring)
  have gHalf : ∀ (hg : γ = (Real.pi + α) / 2), Rt α → Rt γ := fun hg a =>
    rt_eq (rt_mul (1 / 2 : ℚ) (rt_add hpi a)) (by rw [hg]; push_cast; ring)
  have gTwoThirds : ∀ (hg : γ = 2 * Real.pi / 3), Rt γ := fun hg =>
    rt_eq (rt_mul (2 / 3 : ℚ) hpi) (by rw [hg]; push_cast; ring)
  have fromB : ∀ (hb : β = (Real.pi - 3 * α) / 2), Rt β → Rt α := fun hb b =>
    rt_eq (rt_mul (1 / 3 : ℚ) (rt_sub hpi (rt_mul (2 : ℚ) b))) (by push_cast; linarith)
  unfold Out at h
  rcases h with h | ⟨hg, h⟩ | ⟨ha, h⟩ | ⟨hg, h⟩ | ⟨hb, hg, h | h | h | h | h⟩ | ⟨hg, h | h | h | h | h | h⟩
  · exact rt_T3 h h0 h1 h2
  · obtain ⟨a, -, b⟩ := rt_T3 h h0 h1 h2
    exact ⟨a, h2x β b, by rw [hg]; exact rt_eq (rt_mul (1 / 2 : ℚ) hpi) (by push_cast; ring)⟩
  · exfalso; obtain ⟨e0, e1, e2⟩ := T3_eq h; apply hne; rw [e0, e1, e2, ha]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromA a (rt_eq (rt_mul (2 : ℚ) a) (by rw [hg]; push_cast; ring))
  · obtain ⟨a, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromA a (gHalf hg a)
  · obtain ⟨b, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromAB (fromB hb b) b
  · obtain ⟨a, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromA a (gHalf hg a)
  · obtain ⟨a, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromA a (gHalf hg a)
  · obtain ⟨b, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromAB (fromB hb b) b
  · obtain ⟨a, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromA a (gTwoThirds hg)
  · obtain ⟨a, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromA a (gTwoThirds hg)
  · obtain ⟨a, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromA a (gTwoThirds hg)
  · obtain ⟨a, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromA a (gTwoThirds hg)
  · obtain ⟨a, -, -⟩ := rt_T3 h h0 h1 h2
    exact fromA (h2x α a) (gTwoThirds hg)
  · exfalso
    obtain ⟨e0, e1, e2⟩ := T3_eq h
    apply hne
    have : α + β = Real.pi / 3 := by rw [hg] at hs; linarith
    rw [e0, e1, e2, this]; exact ⟨rfl, rfl, rfl⟩

end Erdos634.Draft.LaczFormal.T51i11

#print axioms Erdos634.Draft.LaczFormal.T51i11.rt_of_out
