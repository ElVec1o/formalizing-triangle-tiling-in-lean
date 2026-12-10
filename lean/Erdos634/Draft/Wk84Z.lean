import Mathlib
import Erdos634.Draft.BeesonMap25b
import Erdos634.Draft.BeesonMap24a
import Erdos634.Draft.Wk22Z51Wit

/-!
# Wk84Z: Beeson-Zhang Lemma 3.4, Lemma 3.5 and Theorem 3.7 AS PRINTED, for every real `CongruentDissection` (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Michael Beeson and Yan X Zhang (arXiv 2604.01314v1, Definition 3.3, Lemmas 3.4, 3.5, Theorem 3.7), Beeson-Rosu, Laczkovich
(DCG 48 (2012), the route of `bz_thm11`), Herdt and Zhang (the 1215-tiling witness of `bz_thm11`).
Rows: Z-L3.4, Z-L3.5, Z-T3.7 (map v46: PARTIAL / PARTIAL / DONE-WITH-HYPOTHESIS, blockers = fan ordering and the graphs on a real dissection).

**ROUTE DIFFERS FROM THE PRINT (read this).**  The print derives Theorem 1.1 FROM Lemmas 3.4/3.5.  The corpus already proves Theorem 1.1
hypothesis-free by another route (`LaczFormal.RG.bz_thm11`, printed form `BeesonMap25b.z_t11`; it does not use Lemma 3.4 or 3.5).
With commensurable sides the relations `j a = p b + q c` (Definition 3.3, no condition that the relation is witnessed in the tiling; the
print's own Remark after Lemma 3.4 says so) exist trivially.  So the printed STATEMENTS of 3.4, 3.5, 3.7 are corollaries.
What is NOT obtained this way: the printed graph arguments (Gamma_a, Gamma_c degree counts) as theorems about a tiling.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.BeesonMap24 Erdos634.Draft.LaczFormal Erdos634.Draft.LaczFormal.RG
  Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.BeesonMap25b

namespace Erdos634.Draft.Wk84Z

variable {N : ℕ}

/-- Commensurable `x, y` give both relations `j x = p y + q z` and `j y = p x + q z` (with `q = 0`). -/
theorem sideRel_of_comm {x y : ℝ} (z : ℝ) (h : Comm x y) : SideRel x y z ∧ SideRel y x z := by
  obtain ⟨p, q, hp, hq, e⟩ := h
  refine ⟨⟨p, q, 0, hp, ?_⟩, ⟨q, p, 0, hq, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith

/-- Same for the pair `(x, z)` with the middle letter `y`: `j x = p y + q z` with `p = 0`, and `j z = p x + q y` with `q = 0`. -/
theorem sideRel_of_comm' {x z : ℝ} (y : ℝ) (h : Comm x z) : SideRel z x y := by
  obtain ⟨p, q, -, hq, e⟩ := h
  refine ⟨q, p, 0, hq, ?_⟩
  push_cast; linarith

/-- Printed condition (i) of Lemma 3.4: every tile supported by the boundary of `ABC` has its `c` edge on the boundary. -/
def CondI (D : CongruentDissection N) (c : ℝ) : Prop :=
  ∀ t : Fin N, (∃ k j : Fin 3, (D.tile t).edge k ⊆ segment ℝ (D.target.pts j) (D.target.pts (j + 1))) →
    ∃ k j : Fin 3, (D.tile t).edge k ⊆ segment ℝ (D.target.pts j) (D.target.pts (j + 1)) ∧
      dist ((D.tile t).pts k) ((D.tile t).pts (k + 1)) = c

/-- Printed condition (ii) of Lemma 3.4: `ABC` is equilateral or has angles `(pi/3, 2 alpha, 2 beta)` (in some order). -/
def CondII (D : CongruentDissection N) (α : ℝ) : Prop :=
  (∀ j, D.target.angleAt j = Real.pi / 3) ∨
    ∃ τ : Equiv.Perm (Fin 3), D.target.angleAt (τ 0) = Real.pi / 3 ∧ D.target.angleAt (τ 1) = 2 * α ∧
      D.target.angleAt (τ 2) = 2 * (Real.pi / 3 - α)

/-- **Printed Beeson-Zhang Lemma 3.5**: an `N`-tiling of `ABC` by `(alpha, beta, 2 pi/3)` with `alpha` not a rational multiple of `pi`,
`ABC` not similar to the tile: there exist both an `a`-relation and a `b`-relation. -/
theorem z_l35 (D : CongruentDissection N) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : D.model.TwoPiThreeData α a b c) (hNS : NotSim D) : SideRel a b c ∧ SideRel b a c :=
  sideRel_of_comm c (bz_thm11 D hα h hNS).1

/-- A `c`-relation always exists under the hypotheses of Theorem 1.1 (stronger than the printed disjunction of Lemma 3.4). -/
theorem c_relation (D : CongruentDissection N) {α a b c : ℝ} (h : D.model.TwoPiThreeData α a b c)
    (hnc : ¬ CommAngles D.model) (hNS : NotSim D) : SideRel c a b :=
  sideRel_of_comm' b (z_t11 D h hnc hNS).2

/-- **Printed Beeson-Zhang Lemma 3.4**: noncommensurable angles, `ABC` not similar to the tile: either there is a `c`-relation, or
`ABC` satisfies (i) and (ii).  (The first alternative always holds, `c_relation`.) -/
theorem z_l34 (D : CongruentDissection N) {α a b c : ℝ} (h : D.model.TwoPiThreeData α a b c)
    (hnc : ¬ CommAngles D.model) (hNS : NotSim D) : SideRel c a b ∨ (CondI D c ∧ CondII D α) :=
  Or.inl (c_relation D h hnc hNS)

/-- **Printed Beeson-Zhang Theorem 3.7**: noncommensurable angles, `ABC` not similar to the tile: the tile has commensurable sides,
unless `ABC` satisfies (i) and (ii).  (Hypothesis-free; replaces `BeesonMap24.z_t37_of_lemmas`.) -/
theorem z_t37 (D : CongruentDissection N) {α a b c : ℝ} (h : D.model.TwoPiThreeData α a b c)
    (hnc : ¬ CommAngles D.model) (hNS : NotSim D) : (Comm a b ∧ Comm a c) ∨ (CondI D c ∧ CondII D α) :=
  Or.inl (z_t11 D h hnc hNS)

/-- Witness (kernel-checked 143-tiling): every hypothesis of `z_l34`, `z_l35`, `z_t37` holds together; conclusions for the sides
`14 * (3, 5, 7)`. -/
theorem witness_143 : SideRel (14 * 3 : ℝ) (14 * 5) (14 * 7) ∧ SideRel (14 * 5 : ℝ) (14 * 3) (14 * 7) ∧
    SideRel (14 * 7 : ℝ) (14 * 3) (14 * 5) := by
  obtain ⟨D, α, τ, data, hnc, -, hNS, -⟩ := hyp_143
  have hα := notRat_of_notCommAngles data hnc
  exact ⟨(z_l35 D hα data hNS).1, (z_l35 D hα data hNS).2, c_relation D data hnc hNS⟩

/-- A `2 pi/3` tile in the labelling of `Wk22Z51Real.ZData` gives `TwoPiThreeData` with sides `sideLen D 0, 1, 2`. -/
theorem data_of_zdata (D : CongruentDissection N) {α : ℝ} (hz : Erdos634.Draft.Wk22Z51Real.ZData D α) :
    D.model.TwoPiThreeData α (sideLen D 0) (sideLen D 1) (sideLen D 2) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have s0 : σ 0 = 2 := by decide
  have s1 : σ 1 = 0 := by decide
  have s2 : σ 2 = 1 := by decide
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s0]; exact hz.a
  · rw [s0]; rfl
  · rw [s1]; exact hz.b
  · rw [s1]; rfl
  · rw [s2]; exact hz.g
  · rw [s2]; rfl

/-- **Negative control** (`NotSim` cannot be dropped from Lemma 3.4 / Theorem 3.7).  The `K = 2` ladder of the triangle with sides
`(1, 2, sqrt 7)` (`Wk22Z51Wit`) meets every other hypothesis, but there is NO `c`-relation, the sides are NOT commensurable, condition
(ii) FAILS, and (consequently, by the theorem) the target IS similar to the tile. -/
theorem control_notSim : ∃ (D : CongruentDissection (2 * 2)) (α : ℝ),
    D.model.TwoPiThreeData α (sideLen D 0) (sideLen D 1) (sideLen D 2) ∧ ¬ CommAngles D.model ∧
    ¬ SideRel (sideLen D 2) (sideLen D 0) (sideLen D 1) ∧ ¬ Comm (sideLen D 0) (sideLen D 2) ∧ ¬ NotSim D ∧ ¬ CondII D α := by
  obtain ⟨D, α, hz, ⟨q, hq⟩, hirr⟩ := Erdos634.Draft.Wk22Z51Wit.z51_witness
  have data := data_of_zdata D hz
  have hnc : ¬ CommAngles D.model := by
    intro hc
    obtain ⟨r, hr⟩ := (commAngles_iff _).1 hc 2
    rw [hz.a] at hr
    exact hz.irr ⟨r, hr⟩
  have ha : 0 < sideLen D 0 := Erdos634.Draft.Wk22Z41Real.sideLen_pos D 0
  have hb : 0 < sideLen D 1 := Erdos634.Draft.Wk22Z41Real.sideLen_pos D 1
  have hqpos : (0 : ℝ) < q := by rw [← hq]; exact div_pos ha hb
  have hab : sideLen D 0 = (q : ℝ) * sideLen D 1 := (div_eq_iff hb.ne').mp hq
  have hbc : sideLen D 1 = sideLen D 0 * (q : ℝ)⁻¹ := by
    rw [hab, mul_comm (q : ℝ), mul_assoc, mul_inv_cancel₀ hqpos.ne', mul_one]
  have hnrel : ¬ SideRel (sideLen D 2) (sideLen D 0) (sideLen D 1) := by
    rintro ⟨j, p, r, hj, e⟩
    have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    apply hirr
    refine ⟨((p : ℚ) + r * q⁻¹) / j, ?_⟩
    have e1 : (j : ℝ) * sideLen D 2 = ((p : ℝ) + r * (q : ℝ)⁻¹) * sideLen D 0 := by
      rw [e, hbc]; ring
    have e2 : sideLen D 2 = ((((p : ℚ) + r * q⁻¹) / j : ℚ) : ℝ) * sideLen D 0 := by
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff hjR, mul_comm (sideLen D 2)]
      exact e1
    rw [e2, mul_div_assoc, div_self ha.ne', mul_one]
  have hncomm : ¬ Comm (sideLen D 0) (sideLen D 2) := fun h => hnrel (sideRel_of_comm' (sideLen D 1) h)
  have hsim : ¬ NotSim D := fun h => hnrel (c_relation D data hnc h)
  refine ⟨D, α, data, hnc, hnrel, hncomm, hsim, ?_⟩
  intro h2
  have hpi := Real.pi_pos
  obtain ⟨hr0, hr1⟩ := data.alpha_range
  unfold NotSim at hsim
  push Not at hsim
  obtain ⟨ρ, hρ⟩ := hsim
  obtain ⟨j, hj⟩ := ρ.surjective 1
  have hg : D.target.angleAt j = 2 * Real.pi / 3 := by
    rw [hρ j, hj]; exact hz.g
  rcases h2 with h | ⟨τ, t0, t1, t2⟩
  · rw [h j] at hg; linarith
  · obtain ⟨k, hk⟩ := τ.surjective j
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk3 with rfl | rfl | rfl
    · rw [← hk, t0] at hg; linarith
    · rw [← hk, t1] at hg; linarith
    · rw [← hk, t2] at hg; linarith

end Erdos634.Draft.Wk84Z

#print axioms Erdos634.Draft.Wk84Z.z_l34
#print axioms Erdos634.Draft.Wk84Z.z_l35
#print axioms Erdos634.Draft.Wk84Z.z_t37
#print axioms Erdos634.Draft.Wk84Z.c_relation
#print axioms Erdos634.Draft.Wk84Z.witness_143
#print axioms Erdos634.Draft.Wk84Z.control_notSim
