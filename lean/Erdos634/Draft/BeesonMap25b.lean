import Mathlib
import Erdos634.Draft.LaczFormalBZL7d7
import Erdos634.Draft.LaczFormalL2a

/-!
# Beeson map, batch 25b: Z-T1.1, Z-T5.3 and R-L18 (Beeson-Zhang, arXiv 2604.01314, Theorem 1.1 and Theorem 5.3) in the printed form

NOTE, UNAUDITED.  Credit: Michael Beeson and Yuxuan (Y. X.) Zhang (arXiv 2604.01314v1, Theorems 1.1, 3.7, 5.2, 5.3), Miklos Laczkovich
(DCG 48 (2012), Thm 2.1 and invariant Phi), Michael Beeson and Rosu, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Theorem 1.1: a triangle ABC tiled by a tile R with sides `(a, b, c)` and NONCOMMENSURABLE angles `(alpha, beta, gamma = 2 pi/3)`;
if ABC is not similar to R, then R has commensurable sides.  `z_t11` is that statement for a `CongruentDissection` (any `N`, reflections
allowed): `¬ CommAngles D.model` is "noncommensurable angles", `NotSim D` is "not similar", the conclusion is `Comm a b ∧ Comm a c`.
It is `LaczFormal.RG.bz_thm11` (route differs from the print, see its header) after turning "noncommensurable angles" into `alpha ∉ Q pi`.

Printed Theorem 5.3: the triangle with angles `(2 alpha, pi/3, 2 beta)` at `A, B, C`, tiled by `(alpha, beta, 2 pi/3)` with noncommensurable
angles: the tile has commensurable sides.  `z_t53` states it with the labelling an arbitrary permutation `τ`; its non-similarity is derived
(the corner `pi/3` is no angle of the tile when `alpha ∉ Q pi`), not assumed.  `witness_143_t53` shows every hypothesis is met by the
kernel-checked 143-tiling (target `14 * (39, 49, 55)`, tile `14 * (3, 5, 7)`).
-/

namespace Erdos634.Draft.BeesonMap25b

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Thm21
  Erdos634.Draft.LaczFormal.BZL7Wit Erdos634.Draft.G3CAng Erdos634.Draft.TheoremPConditional

/-- Noncommensurable angles of the `2 pi/3` tile `(alpha, pi/3 - alpha, 2 pi/3)` means `alpha ∉ Q pi`. -/
theorem notRat_of_notCommAngles {α a b c : ℝ} {T : Tri} (h : T.TwoPiThreeData α a b c) (hnc : ¬ CommAngles T) :
    ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi := by
  rintro ⟨r, hr⟩
  apply hnc
  rw [commAngles_iff]
  obtain ⟨σ, e0, -, e1, -, e2, -⟩ := h
  intro k
  obtain ⟨j, rfl⟩ := σ.surjective k
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · exact ⟨r, e0.trans hr⟩
  · exact ⟨1 / 3 - r, by rw [e1, hr]; push_cast; ring⟩
  · exact ⟨2 / 3, by rw [e2]; push_cast; ring⟩

/-- **Printed Beeson-Zhang Theorem 1.1** (`Z-T1.1`, also `R-T2`'s irrational-angle form), for a real `CongruentDissection` of a triangle. -/
theorem z_t11 {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ} (h : D.model.TwoPiThreeData α a b c)
    (hnc : ¬ CommAngles D.model) (hNS : NotSim D) : Comm a b ∧ Comm a c :=
  bz_thm11 D (notRat_of_notCommAngles h hnc) h hNS

/-- **Printed Beeson-Zhang Theorem 5.3** (`Z-T5.3`): target angles `(2 alpha, pi/3, 2 beta)` at the corners (in some order `τ`). -/
theorem z_t53 {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ} (h : D.model.TwoPiThreeData α a b c)
    (hnc : ¬ CommAngles D.model) (τ : Equiv.Perm (Fin 3))
    (t0 : D.target.angleAt (τ 0) = 2 * α) (t1 : D.target.angleAt (τ 1) = Real.pi / 3)
    (t2 : D.target.angleAt (τ 2) = 2 * (Real.pi / 3 - α)) : Comm a b ∧ Comm a c := by
  have hα := notRat_of_notCommAngles h hnc
  have hpi := Real.pi_pos
  have hNS : NotSim D := notSim_of_no_match D h (τ 1)
    (by rw [t1]; intro e; exact hα ⟨1 / 3, by push_cast; linarith⟩)
    (by rw [t1]; intro e; exact hα ⟨0, by push_cast; linarith⟩)
    (by rw [t1]; intro e; linarith)
  exact z_t11 D h hnc hNS

/-- **Printed Beeson-Rosu Lemma 18** (`R-L18`): `T` with incommensurable angles tiled by `R = (alpha, beta, 2 pi/3)`, `T` not similar to
`R`: the sides of `R` are commensurable.  Printed proof: Lemma 1 (R incommensurable, `lemma1a`), then Theorem 2; here Theorem 1.1 (`z_t11`)
suffices because `R` has the angle `2 pi/3`. -/
theorem r_l18 {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ} (h : D.model.TwoPiThreeData α a b c)
    (hT : ¬ CommAngles D.target) (hNS : NotSim D) : Comm a b ∧ Comm a c :=
  z_t11 D h (fun hm => hT (lemma1a D hm)) hNS

/-- The 143-tiling meets every hypothesis of `z_t53`, `z_t11`, `r_l18` (model/target incommensurable, labelling `τ`). -/
theorem hyp_143 : ∃ (D : CongruentDissection 143) (α : ℝ) (τ : Equiv.Perm (Fin 3)),
    D.model.TwoPiThreeData α (14 * 3) (14 * 5) (14 * 7) ∧ ¬ CommAngles D.model ∧ ¬ CommAngles D.target ∧ NotSim D ∧
    D.target.angleAt (τ 0) = 2 * α ∧ D.target.angleAt (τ 1) = Real.pi / 3 ∧ D.target.angleAt (τ 2) = 2 * (Real.pi / 3 - α) := by
  obtain ⟨D, t01, t12, t20, m01, m12, m20⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  have T2 : D.target.oppLen 2 = 14 * 39 :=
    dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 39 : ℝ) ^ 2 = 298116 by norm_num]; exact t01)
  have T0 : D.target.oppLen 0 = 14 * 49 :=
    dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 49 : ℝ) ^ 2 = 470596 by norm_num]; exact t12)
  have T1 : D.target.oppLen 1 = 14 * 55 :=
    dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 55 : ℝ) ^ 2 = 592900 by norm_num]; exact t20)
  have M2 : D.model.oppLen 2 = 14 * 3 :=
    dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 3 : ℝ) ^ 2 = 1764 by norm_num]; exact m01)
  have M0 : D.model.oppLen 0 = 14 * 5 :=
    dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 5 : ℝ) ^ 2 = 4900 by norm_num]; exact m12)
  have M1 : D.model.oppLen 1 = 14 * 7 :=
    dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 7 : ℝ) ^ 2 = 9604 by norm_num]; exact m20)
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2 with hσ
  have σ0 : σ 0 = 2 := by decide
  have σ1 : σ 1 = 0 := by decide
  have σ2 : σ 2 = 1 := by decide
  have o0 : D.model.oppLen (σ 0) = 14 * 3 := by rw [σ0]; exact M2
  have o1 : D.model.oppLen (σ 1) = 14 * 5 := by rw [σ1]; exact M0
  have o2 : D.model.oppLen (σ 2) = 14 * 7 := by rw [σ2]; exact M1
  have data : D.model.TwoPiThreeData (D.model.angleAt (σ 0)) (14 * 3) (14 * 5) (14 * 7) :=
    tp_data D.model σ 14 3 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) o0 o1 o2
  set α := D.model.angleAt (σ 0) with hα
  have cosα : Real.cos α = 13 / 14 := by
    rw [hα, cos_s0 D.model σ (by rw [o1]; norm_num) (by rw [o2]; norm_num), o0, o1, o2]; norm_num
  have α_irr : IrrPi α :=
    irrPi_of_cos α (13 / 14) (by rw [cosα]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_pos
  obtain ⟨hr0, hr1⟩ := data.alpha_range
  have A0 : D.target.angleAt 0 = Real.pi / 3 := by
    have key : Real.cos (D.target.angleAt 0) = 1 / 2 := by
      have := cos_s0 D.target 1 (by simp [T1]) (by simp [T2])
      simp only [Equiv.Perm.coe_one, id_eq] at this
      rw [this, T0, T1, T2]; norm_num
    exact Real.injOn_cos (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _)
      ⟨by positivity, by linarith⟩ (key.trans Real.cos_pi_div_three.symm)
  have A2 : D.target.angleAt 2 = 2 * α := by
    have key : Real.cos (D.target.angleAt 2) = Real.cos (2 * α) := by
      have := cos_s2 D.target 1 (by simp [T0]) (by simp [T1])
      simp only [Equiv.Perm.coe_one, id_eq] at this
      rw [this, T0, T1, T2, Real.cos_two_mul, cosα]; norm_num
    exact Real.injOn_cos (Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' _ _ _)
      ⟨by linarith, by linarith⟩ key
  have A1 : D.target.angleAt 1 = 2 * (Real.pi / 3 - α) := by
    have hs := D.target.angleAt_sum
    simp only [Fin.sum_univ_three] at hs
    linarith
  have hnc : ¬ CommAngles D.model := fun hc => by
    obtain ⟨q, hq⟩ := (commAngles_iff _).1 hc (σ 0)
    exact α_irr ⟨q, hq⟩
  have hT : ¬ CommAngles D.target := fun hc => by
    obtain ⟨q, hq⟩ := (commAngles_iff _).1 hc 2
    rw [A2] at hq
    exact α_irr ⟨q / 2, by push_cast; linarith⟩
  have hNS : NotSim D := notSim_of_no_match D data 0 (by rw [A0]; intro e; exact α_irr ⟨1 / 3, by push_cast; linarith⟩)
    (by rw [A0]; intro e; linarith) (by rw [A0]; intro e; linarith)
  exact ⟨D, α, σ, data, hnc, hT, hNS, by rw [σ0, A2], by rw [σ1, A0], by rw [σ2, A1]⟩

/-- witness: the 143-tiling meets every hypothesis of `z_t53`; conclusion `3:5:7` commensurable. -/
theorem witness_143_t53 : Comm (14 * 3) (14 * 5) ∧ Comm (14 * 3) (14 * 7) := by
  obtain ⟨D, α, τ, data, hnc, -, -, t0, t1, t2⟩ := hyp_143
  exact z_t53 D data hnc τ t0 t1 t2

/-- witness for `r_l18`. -/
theorem witness_143_l18 : Comm (14 * 3) (14 * 5) ∧ Comm (14 * 3) (14 * 7) := by
  obtain ⟨D, α, τ, data, -, hT, hNS, -⟩ := hyp_143
  exact r_l18 D data hT hNS

end Erdos634.Draft.BeesonMap25b

#print axioms Erdos634.Draft.BeesonMap25b.z_t11
#print axioms Erdos634.Draft.BeesonMap25b.z_t53
#print axioms Erdos634.Draft.BeesonMap25b.witness_143_t53
#print axioms Erdos634.Draft.BeesonMap25b.r_l18
#print axioms Erdos634.Draft.BeesonMap25b.witness_143_l18
