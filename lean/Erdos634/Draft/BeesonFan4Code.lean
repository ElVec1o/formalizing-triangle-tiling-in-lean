import Mathlib
import Erdos634.Draft.BeesonMap29a
import Erdos634.Draft.BeesonMap18h

/-!
# VertexFan 4, part 1: the direction code of Beeson (1206.2229 v4) Lemma 19 / Definition 6 as a `DirCode`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 19, Definition 6), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Given a base angle `b0` and `delta` with the injectivity of `(n, eps) -> n delta + eps pi` (`Inj`, printed Lemma 19: `delta/pi`
irrational), `mkCode b0 delta` is a total `DirCode`: a direction `d` whose angle minus `b0` equals `n delta + eps pi` gets the
code `(n, eps mod 2)` (well defined by `Inj`); every other direction gets the half-plane code of `BeesonMap29a.halfCode`.
`mkCode_spec` is the only property used later.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonMap29a

namespace Erdos634.BeesonFan4

open scoped Classical

/-- Injectivity of `(n, eps) -> n delta + eps pi` (the printed consequence of `delta/pi` irrational), in the form used. -/
def Inj (δ : ℝ) : Prop :=
  ∀ n ε : ℤ, n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) = 0 → n = 0

/-- `d` is in the coset `b0 + <delta, pi>`. -/
def Rep (b0 : Real.Angle) (δ : ℝ) (d : Dir) : Prop :=
  ∃ n ε : ℤ, d.angle - b0 = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle)

theorem zsmul_pi_eq_zero {m : ℤ} (h : m • ((Real.pi : ℝ) : Real.Angle) = 0) : ∃ q : ℤ, m = 2 * q := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hm with hm | hm
  · exact ⟨m / 2, by omega⟩
  · exfalso
    have h1 : m = 2 * (m / 2) + 1 := by omega
    have h2 : m • ((Real.pi : ℝ) : Real.Angle) = ((Real.pi : ℝ) : Real.Angle) := by
      conv_lhs => rw [h1]
      rw [add_smul, mul_comm 2 (m / 2), mul_smul, Real.Angle.two_zsmul_coe_pi, smul_zero, zero_add, one_smul]
    rw [h2] at h
    obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp h
    have hp := Real.pi_pos
    simp only [zsmul_eq_mul] at hn
    have h3 : ((2 * n : ℤ) : ℝ) = 1 := by
      push_cast
      have : (n : ℝ) * (2 * Real.pi) = Real.pi := hn
      nlinarith
    have h4 : (2 * n : ℤ) = 1 := by exact_mod_cast h3
    omega

theorem rep_unique {δ : ℝ} (hinj : Inj δ) {b0 : Real.Angle} {d : Dir} {n ε n' ε' : ℤ}
    (h : d.angle - b0 = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle))
    (h' : d.angle - b0 = n' • ((δ : ℝ) : Real.Angle) + ε' • ((Real.pi : ℝ) : Real.Angle)) :
    n = n' ∧ ε % 2 = ε' % 2 := by
  have h3 : n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle)
      - (n' • ((δ : ℝ) : Real.Angle) + ε' • ((Real.pi : ℝ) : Real.Angle)) = 0 := by
    rw [← h, ← h']; exact sub_self _
  have h2 : (n - n') • ((δ : ℝ) : Real.Angle) + (ε - ε') • ((Real.pi : ℝ) : Real.Angle) = 0 := by
    rw [sub_smul, sub_smul]
    calc _ = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle)
        - (n' • ((δ : ℝ) : Real.Angle) + ε' • ((Real.pi : ℝ) : Real.Angle)) := by abel
      _ = 0 := h3
  have hn := hinj _ _ h2
  have h4 : (ε - ε') • ((Real.pi : ℝ) : Real.Angle) = 0 := by
    rw [hn, zero_smul, zero_add] at h2; exact h2
  obtain ⟨q, hq⟩ := zsmul_pi_eq_zero h4
  exact ⟨by omega, by omega⟩

theorem rep_neg {b0 : Real.Angle} {δ : ℝ} {d : Dir} (h : Rep b0 δ d) : Rep b0 δ (Dir.neg d) := by
  obtain ⟨n, ε, h⟩ := h
  refine ⟨n, ε + 1, ?_⟩
  rw [Erdos634.Geometry.Dir.angle_neg, add_sub_right_comm, h, add_smul, one_smul]
  abel

theorem rep_neg_iff {b0 : Real.Angle} {δ : ℝ} {d : Dir} : Rep b0 δ (Dir.neg d) ↔ Rep b0 δ d := by
  refine ⟨fun h => ?_, rep_neg⟩
  have := rep_neg h
  rwa [Dir.neg_involutive d] at this

noncomputable def nF (b0 : Real.Angle) (δ : ℝ) (d : Dir) : ℤ :=
  if h : Rep b0 δ d then h.choose else 0

noncomputable def eF (b0 : Real.Angle) (δ : ℝ) (d : Dir) : ℤ :=
  if h : Rep b0 δ d then (h.choose_spec.choose) % 2 else halfCode.e d

theorem raw_spec {δ : ℝ} (hinj : Inj δ) {b0 : Real.Angle} {d : Dir} {n ε : ℤ}
    (h : d.angle - b0 = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle)) :
    nF b0 δ d = n ∧ eF b0 δ d = ε % 2 := by
  have hr : Rep b0 δ d := ⟨n, ε, h⟩
  have h1 := hr.choose_spec.choose_spec
  have hu := rep_unique hinj h h1
  unfold nF eF
  rw [dif_pos hr, dif_pos hr]
  exact ⟨hu.1.symm, hu.2.symm ▸ rfl⟩

/-- **The code.** -/
noncomputable def mkCode (b0 : Real.Angle) (δ : ℝ) (hinj : Inj δ) : DirCode where
  n := nF b0 δ
  e := eF b0 δ
  hn := by
    intro d
    by_cases hd : Rep b0 δ d
    · obtain ⟨n, ε, h⟩ := hd
      have h' : (Dir.neg d).angle - b0 = n • ((δ : ℝ) : Real.Angle) + (ε + 1) • ((Real.pi : ℝ) : Real.Angle) := by
        rw [Erdos634.Geometry.Dir.angle_neg, add_sub_right_comm, h, add_smul, one_smul]; abel
      rw [(raw_spec hinj h').1, (raw_spec hinj h).1]
    · have hd' : ¬ Rep b0 δ (Dir.neg d) := fun h => hd (rep_neg_iff.mp h)
      unfold nF; rw [dif_neg hd, dif_neg hd']
  he := by
    intro d
    by_cases hd : Rep b0 δ d
    · obtain ⟨n, ε, h⟩ := hd
      have h' : (Dir.neg d).angle - b0 = n • ((δ : ℝ) : Real.Angle) + (ε + 1) • ((Real.pi : ℝ) : Real.Angle) := by
        rw [Erdos634.Geometry.Dir.angle_neg, add_sub_right_comm, h, add_smul, one_smul]; abel
      rw [(raw_spec hinj h').2, (raw_spec hinj h).2]
      exact ⟨ε / 2 - (ε + 1) / 2, by omega⟩
    · have hd' : ¬ Rep b0 δ (Dir.neg d) := fun h => hd (rep_neg_iff.mp h)
      unfold eF; rw [dif_neg hd, dif_neg hd']
      exact halfCode.he d

theorem mkCode_spec {δ : ℝ} (hinj : Inj δ) {b0 : Real.Angle} {d : Dir} {n ε : ℤ}
    (h : d.angle - b0 = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle)) :
    (mkCode b0 δ hinj).n d = n ∧ (mkCode b0 δ hinj).e d = ε % 2 := raw_spec hinj h

/-- `Inj delta` from the irrationality of `alpha / pi` when `3 alpha + 2 beta = pi`, `delta = alpha + beta`. -/
theorem inj_of_irr {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) : Inj δ := by
  intro n ε h
  by_contra hn
  rw [← Real.Angle.coe_zsmul, ← Real.Angle.coe_zsmul, ← Real.Angle.coe_add] at h
  obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.mp h
  simp only [zsmul_eq_mul] at hm
  have hp := Real.pi_pos
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  apply hirr
  refine ⟨1 - 2 * (2 * m - ε) / n, ?_⟩
  push_cast
  have hb : β = (Real.pi - 3 * α) / 2 := by linarith
  have hd : δ = Real.pi / 2 - α / 2 := by rw [hδ, hb]; ring
  rw [hd] at hm
  field_simp
  nlinarith [hm]

end Erdos634.BeesonFan4

#print axioms Erdos634.BeesonFan4.mkCode
#print axioms Erdos634.BeesonFan4.mkCode_spec
#print axioms Erdos634.BeesonFan4.inj_of_irr
