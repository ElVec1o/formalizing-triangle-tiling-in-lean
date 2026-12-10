import Mathlib
import Erdos634.Draft.L1990LocI

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3, printed non-convex form: bridge for the formalization of "convex angle at V"

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

`L1990Loc.VertOK` formalizes "the angle of `P` at the vertex `V` is convex" as `∃ ε > 0, Convex ℝ (Z ∩ ball V ε)` (clause CV).  This file relates that choice to
the interior angle at a proper polygon corner.

CONFIGURATION (what is assumed, the local picture at a proper corner `V` of a polygon region `Z`): `u, w` are the directions of the two edges at `V`, with
`crs u w ≠ 0` (proper corner: the edges are not parallel; for a simple loop with `hcorner`, `crs_eq_neg_oriP` shows `oriP (v (i-1)) (v i) (v (i+1)) ≠ 0` is exactly this),
`Z` is closed, regular at `V` (`V ∈ closure (interior Z)`), and near `V` the frontier of `Z` consists of the two edge rays only:
`frontier Z ∩ ball V ε = (Ray V u ∪ Ray V w) ∩ ball V ε` (`hfr`).  (This is the local form of `EdgeData` at a vertex where exactly two edges meet.)

PROVED (`convex_angle_bridge`), with `θ = InnerProductGeometry.angle u w`:
* `0 < θ < π` (the edge directions are not parallel);
* (dichotomy) `Z ∩ ball V ε` is EITHER the closed sector `Wc` of opening `θ < π` (the wedge between the rays) OR the closed sector `Rcl = (open wedge)ᶜ` of opening `2π − θ > π`
  (the reflex side), intersected with the ball; no other local shape occurs;
* `(∃ ε' > 0, Convex ℝ (Z ∩ ball V ε')) ↔ Z ∩ ball V ε = Wc ∩ ball V ε`: (CV) holds exactly when `Z` locally fills the sector of opening `θ < π`;
  and (CV) fails (for EVERY radius) exactly when `Z` locally fills the sector of opening `2π − θ > π`.
Not proved, and not claimed: (a) that the hypothesis `hfr` follows from `EdgeData` / `SimpleLoop` at a vertex `v j` (this needs: the other edges of the loop are at positive distance from
`v j`, and `ε` at most the two edge lengths); (b) the orientation-dependent statement "interior angle `< π` iff `oriP` has a fixed sign for a counter-clockwise loop"
(orientation bookkeeping for `SimpleLoop` is not formalized here).  "The opening of a sector is `θ` resp. `2π − θ`" is the definition of the angle between two rays and the complementary
reflex angle; no measure of the sector is computed.
-/

namespace Erdos634.Draft.Wk23ConvexAngleBridge

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990Loc

/-- cross product of the two edge directions. -/
def crs (u w : Plane) : ℝ := u 0 * w 1 - u 1 * w 0

/-- coordinates of `q` in the oblique frame `(V; u, w)`: `q = V + cA • u + cB • w`. -/
noncomputable def cA (V u w q : Plane) : ℝ := ((q 0 - V 0) * w 1 - (q 1 - V 1) * w 0) / crs u w
noncomputable def cB (V u w q : Plane) : ℝ := (u 0 * (q 1 - V 1) - u 1 * (q 0 - V 0)) / crs u w

/-- the ray from `V` in direction `u`. -/
def Ray (V u : Plane) : Set Plane := {q | ∃ t : ℝ, 0 ≤ t ∧ q = V + t • u}

/-- closed wedge (sector of opening `∠(u,w) < π`). -/
def Wc (V u w : Plane) : Set Plane := {q | 0 ≤ cA V u w q ∧ 0 ≤ cB V u w q}
/-- open wedge. -/
def Wo (V u w : Plane) : Set Plane := {q | 0 < cA V u w q ∧ 0 < cB V u w q}
/-- complement of the open wedge: the closed reflex sector (opening `2π − ∠(u,w) > π`). -/
def Rcl (V u w : Plane) : Set Plane := {q | ¬ (0 < cA V u w q ∧ 0 < cB V u w q)}

theorem cA_comb (V u w x y : Plane) (a b : ℝ) (hab : a + b = 1) :
    cA V u w (a • x + b • y) = a * cA V u w x + b * cA V u w y := by
  obtain rfl : b = 1 - a := by linarith
  simp only [cA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem cB_comb (V u w x y : Plane) (a b : ℝ) (hab : a + b = 1) :
    cB V u w (a • x + b • y) = a * cB V u w x + b * cB V u w y := by
  obtain rfl : b = 1 - a := by linarith
  simp only [cB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem cvx_nonneg {f : Plane → ℝ} (hf : ∀ x y a b, a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    Convex ℝ {q | 0 ≤ f q} := by
  intro x hx y hy a b ha hb hab
  show 0 ≤ f (a • x + b • y)
  rw [hf x y a b hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem cvx_pos {f : Plane → ℝ} (hf : ∀ x y a b, a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    Convex ℝ {q | 0 < f q} := by
  intro x hx y hy a b ha hb hab
  show 0 < f (a • x + b • y)
  rw [hf x y a b hab]
  rcases ha.eq_or_lt with h | h
  · subst h
    have : b = 1 := by linarith
    subst this
    simpa using hy
  · have h1 := mul_pos h hx
    have h2 := mul_nonneg hb (le_of_lt hy)
    linarith

theorem cvx_neg {f : Plane → ℝ} (hf : ∀ x y a b, a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    Convex ℝ {q | f q < 0} := by
  intro x hx y hy a b ha hb hab
  show f (a • x + b • y) < 0
  rw [hf x y a b hab]
  rcases ha.eq_or_lt with h | h
  · subst h
    have : b = 1 := by linarith
    subst this
    simpa using hy
  · have h1 := mul_neg_of_pos_of_neg h hx
    have h2 : b * f y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy)
    linarith

theorem convex_Wc (V u w : Plane) : Convex ℝ (Wc V u w) :=
  (cvx_nonneg (fun x y a b h => cA_comb V u w x y a b h)).inter (cvx_nonneg (fun x y a b h => cB_comb V u w x y a b h))

theorem convex_Wo (V u w : Plane) : Convex ℝ (Wo V u w) :=
  (cvx_pos (fun x y a b h => cA_comb V u w x y a b h)).inter (cvx_pos (fun x y a b h => cB_comb V u w x y a b h))

theorem cA_Vu {V u w : Plane} (hc : crs u w ≠ 0) (t : ℝ) : cA V u w (V + t • u) = t := by
  simp only [cA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
  rw [div_eq_iff hc]
  unfold crs
  ring

theorem cB_Vu {V u w : Plane} (t : ℝ) : cB V u w (V + t • u) = 0 := by
  simp only [cB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
  rw [div_eq_zero_iff]
  left
  ring

theorem cA_Vw {V u w : Plane} (t : ℝ) : cA V u w (V + t • w) = 0 := by
  simp only [cA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
  rw [div_eq_zero_iff]
  left
  ring

theorem cB_Vw {V u w : Plane} (hc : crs u w ≠ 0) (t : ℝ) : cB V u w (V + t • w) = t := by
  simp only [cB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
  rw [div_eq_iff hc]
  unfold crs
  ring

theorem cA_neg {V u w : Plane} (hc : crs u w ≠ 0) (t : ℝ) :
    cA V u w (V + t • ((-1 : ℝ) • u + (-1 : ℝ) • w)) = -t := by
  simp only [cA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
  rw [div_eq_iff hc]
  unfold crs
  ring

theorem cB_neg {V u w : Plane} (hc : crs u w ≠ 0) (t : ℝ) :
    cB V u w (V + t • ((-1 : ℝ) • u + (-1 : ℝ) • w)) = -t := by
  simp only [cB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
  rw [div_eq_iff hc]
  unfold crs
  ring

theorem ray_u_eq {V u w : Plane} (hc : crs u w ≠ 0) : Ray V u = {q | 0 ≤ cA V u w q ∧ cB V u w q = 0} := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by rw [cA_Vu hc]; exact ht, cB_Vu t⟩
  · rintro ⟨hA, hB⟩
    refine ⟨cA V u w q, hA, ?_⟩
    have hB' : u 0 * (q 1 - V 1) - u 1 * (q 0 - V 0) = 0 := by
      have := hB
      unfold cB at this
      rwa [div_eq_zero_iff, or_iff_left hc] at this
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : ((q 0 - V 0) * w 1 - (q 1 - V 1) * w 0) / crs u w * u 0 = q 0 - V 0 := by
        rw [div_mul_eq_mul_div, div_eq_iff hc]
        unfold crs
        linear_combination (-(w 0)) * hB'
      unfold cA
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : ((q 0 - V 0) * w 1 - (q 1 - V 1) * w 0) / crs u w * u 1 = q 1 - V 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff hc]
        unfold crs
        linear_combination (-(w 1)) * hB'
      unfold cA
      linarith

theorem ray_w_eq {V u w : Plane} (hc : crs u w ≠ 0) : Ray V w = {q | cA V u w q = 0 ∧ 0 ≤ cB V u w q} := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨cA_Vw t, by rw [cB_Vw hc]; exact ht⟩
  · rintro ⟨hA, hB⟩
    refine ⟨cB V u w q, hB, ?_⟩
    have hA' : (q 0 - V 0) * w 1 - (q 1 - V 1) * w 0 = 0 := by
      have := hA
      unfold cA at this
      rwa [div_eq_zero_iff, or_iff_left hc] at this
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : (u 0 * (q 1 - V 1) - u 1 * (q 0 - V 0)) / crs u w * w 0 = q 0 - V 0 := by
        rw [div_mul_eq_mul_div, div_eq_iff hc]
        unfold crs
        linear_combination (-(u 0)) * hA'
      unfold cB
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : (u 0 * (q 1 - V 1) - u 1 * (q 0 - V 0)) / crs u w * w 1 = q 1 - V 1 := by
        rw [div_mul_eq_mul_div, div_eq_iff hc]
        unfold crs
        linear_combination (-(u 1)) * hA'
      unfold cB
      linarith

theorem small_step (V s : Plane) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ t : ℝ, |t| < δ → V + t • s ∈ Metric.ball V ε := by
  have hcont : Continuous fun t : ℝ => V + t • s := by fun_prop
  have hopen : IsOpen ((fun t : ℝ => V + t • s) ⁻¹' Metric.ball V ε) := Metric.isOpen_ball.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => V + t • s) ⁻¹' Metric.ball V ε := by
    simp only [Set.mem_preimage, zero_smul, add_zero]
    exact Metric.mem_ball_self hε
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hopen 0 h0
  refine ⟨δ, hδ, fun t ht => hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact ht

theorem cases3 (a b : ℝ) : ((0 ≤ a ∧ b = 0) ∨ (a = 0 ∧ 0 ≤ b)) ∨ (0 < a ∧ 0 < b) ∨ (a < 0 ∨ b < 0) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inr (Or.inr (Or.inl ha))
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact Or.inr (Or.inr (Or.inr hb))
    · exact Or.inl (Or.inl ⟨ha.ge, hb⟩)
    · exact Or.inl (Or.inr ⟨ha, hb.le⟩)
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact Or.inr (Or.inr (Or.inr hb))
    · exact Or.inl (Or.inl ⟨ha.le, hb⟩)
    · exact Or.inr (Or.inl ⟨ha, hb⟩)

theorem side_in_or_out {Z P : Set Plane} (hP : IsPreconnected P) (hdisj : ∀ q ∈ P, q ∉ frontier Z) :
    P ⊆ interior Z ∨ ∀ q ∈ P, q ∉ Z := by
  have hdj : Disjoint (interior Z) (closure Z)ᶜ := by
    rw [Set.disjoint_left]
    intro q h1 h2
    exact h2 (interior_subset_closure h1)
  have hsub : P ⊆ interior Z ∪ (closure Z)ᶜ := by
    intro q hq
    by_cases hcl : q ∈ closure Z
    · left
      by_contra h
      exact hdisj q hq ⟨hcl, h⟩
    · right; exact hcl
  rcases hP.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hdj hsub with h | h
  · exact Or.inl h
  · exact Or.inr (fun q hq hqZ => h hq (subset_closure hqZ))

/-- **Dichotomy.** Near a proper corner `V` whose frontier is the two edge rays, `Z` is locally the closed wedge or the closed reflex sector. -/
theorem dichotomy {Z : Set Plane} (hZ : IsClosed Z) {V u w : Plane} (hc : crs u w ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hfr : frontier Z ∩ Metric.ball V ε = (Ray V u ∪ Ray V w) ∩ Metric.ball V ε) (hreg : V ∈ closure (interior Z)) :
    Z ∩ Metric.ball V ε = Wc V u w ∩ Metric.ball V ε ∨ Z ∩ Metric.ball V ε = Rcl V u w ∩ Metric.ball V ε := by
  have hfr' : ∀ q ∈ Metric.ball V ε, q ∈ frontier Z ↔
      ((0 ≤ cA V u w q ∧ cB V u w q = 0) ∨ (cA V u w q = 0 ∧ 0 ≤ cB V u w q)) := by
    intro q hq
    have := Set.ext_iff.1 hfr q
    rw [ray_u_eq hc, ray_w_eq hc] at this
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq] at this
    constructor
    · intro h; exact (this.1 ⟨h, hq⟩).1
    · intro h; exact (this.2 ⟨h, hq⟩).1
  have hVfr : V ∈ frontier Z :=
    (hfr' V (Metric.mem_ball_self hε)).2 (Or.inl ⟨by simp [cA], by simp [cB]⟩)
  have hZsub : ∀ q ∈ Metric.ball V ε, ((0 ≤ cA V u w q ∧ cB V u w q = 0) ∨ (cA V u w q = 0 ∧ 0 ≤ cB V u w q)) → q ∈ Z :=
    fun q hq h => hZ.frontier_subset ((hfr' q hq).2 h)
  -- the two open pieces
  have hP1pre : IsPreconnected (Wo V u w ∩ Metric.ball V ε) := ((convex_Wo V u w).inter (convex_ball V ε)).isPreconnected
  have hpA : Convex ℝ {q : Plane | cA V u w q < 0} := cvx_neg (fun x y a b h => cA_comb V u w x y a b h)
  have hpB : Convex ℝ {q : Plane | cB V u w q < 0} := cvx_neg (fun x y a b h => cB_comb V u w x y a b h)
  have hP2pre : IsPreconnected (({q : Plane | cA V u w q < 0} ∩ Metric.ball V ε) ∪ ({q : Plane | cB V u w q < 0} ∩ Metric.ball V ε)) := by
    obtain ⟨δ, hδ, hb⟩ := small_step V ((-1 : ℝ) • u + (-1 : ℝ) • w) hε
    have hz := hb (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    refine IsPreconnected.union (V + (δ / 2) • ((-1 : ℝ) • u + (-1 : ℝ) • w)) ⟨?_, hz⟩ ⟨?_, hz⟩
      (hpA.inter (convex_ball V ε)).isPreconnected (hpB.inter (convex_ball V ε)).isPreconnected
    · show cA V u w _ < 0
      rw [cA_neg hc]; linarith
    · show cB V u w _ < 0
      rw [cB_neg hc]; linarith
  have hd1 : ∀ q ∈ Wo V u w ∩ Metric.ball V ε, q ∉ frontier Z := by
    rintro q ⟨⟨hA, hB⟩, hq⟩ hf
    rcases (hfr' q hq).1 hf with h | h
    · exact hB.ne' h.2
    · exact hA.ne' h.1
  have hd2 : ∀ q ∈ ({q : Plane | cA V u w q < 0} ∩ Metric.ball V ε) ∪ ({q : Plane | cB V u w q < 0} ∩ Metric.ball V ε),
      q ∉ frontier Z := by
    rintro q (⟨hA, hq⟩ | ⟨hB, hq⟩) hf
    · rcases (hfr' q hq).1 hf with h | h
      · exact absurd h.1 (not_le.2 hA)
      · exact hA.ne h.1
    · rcases (hfr' q hq).1 hf with h | h
      · exact hB.ne h.2
      · exact absurd h.2 (not_le.2 hB)
  rcases side_in_or_out hP1pre hd1 with h1 | h1 <;> rcases side_in_or_out hP2pre hd2 with h2 | h2
  · -- both pieces inside: V would be interior
    exfalso
    have hball : Metric.ball V ε ⊆ Z := by
      intro q hq
      rcases cases3 (cA V u w q) (cB V u w q) with hs | hw | hn
      · exact hZsub q hq hs
      · exact interior_subset (h1 ⟨hw, hq⟩)
      · rcases hn with hn | hn
        · exact interior_subset (h2 (Or.inl ⟨hn, hq⟩))
        · exact interior_subset (h2 (Or.inr ⟨hn, hq⟩))
    exact hVfr.2 (interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hε))
  · -- wedge inside, reflex outside
    left
    ext q
    constructor
    · rintro ⟨hqZ, hq⟩
      refine ⟨?_, hq⟩
      rcases cases3 (cA V u w q) (cB V u w q) with hs | hw | hn
      · rcases hs with hs | hs
        · exact ⟨hs.1, hs.2.ge⟩
        · exact ⟨hs.1.ge, hs.2⟩
      · exact ⟨hw.1.le, hw.2.le⟩
      · exfalso
        rcases hn with hn | hn
        · exact h2 q (Or.inl ⟨hn, hq⟩) hqZ
        · exact h2 q (Or.inr ⟨hn, hq⟩) hqZ
    · rintro ⟨⟨hA, hB⟩, hq⟩
      refine ⟨?_, hq⟩
      rcases cases3 (cA V u w q) (cB V u w q) with hs | hw | hn
      · exact hZsub q hq hs
      · exact interior_subset (h1 ⟨hw, hq⟩)
      · exfalso
        rcases hn with hn | hn
        · exact absurd hA (not_le.2 hn)
        · exact absurd hB (not_le.2 hn)
  · -- reflex inside, wedge outside
    right
    ext q
    constructor
    · rintro ⟨hqZ, hq⟩
      refine ⟨?_, hq⟩
      intro hw
      exact h1 q ⟨hw, hq⟩ hqZ
    · rintro ⟨hR, hq⟩
      refine ⟨?_, hq⟩
      rcases cases3 (cA V u w q) (cB V u w q) with hs | hw | hn
      · exact hZsub q hq hs
      · exact absurd hw hR
      · rcases hn with hn | hn
        · exact interior_subset (h2 (Or.inl ⟨hn, hq⟩))
        · exact interior_subset (h2 (Or.inr ⟨hn, hq⟩))
  · -- both outside: Z is two rays near V, contradicting regularity
    exfalso
    obtain ⟨q, hqb, hqi⟩ := mem_closure_iff.1 hreg _ Metric.isOpen_ball (Metric.mem_ball_self hε)
    have hqZ : q ∈ Z := interior_subset hqi
    rcases cases3 (cA V u w q) (cB V u w q) with hs | hw | hn
    · exact ((hfr' q hqb).2 hs).2 hqi
    · exact h1 q ⟨hw, hqb⟩ hqZ
    · rcases hn with hn | hn
      · exact h2 q (Or.inl ⟨hn, hqb⟩) hqZ
      · exact h2 q (Or.inr ⟨hn, hqb⟩) hqZ

/-- In the reflex case (CV) fails for every radius. -/
theorem Rcl_not_convex {Z : Set Plane} {V u w : Plane} (hc : crs u w ≠ 0) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hZ : Z ∩ Metric.ball V ε = Rcl V u w ∩ Metric.ball V ε) : ¬ Convex ℝ (Z ∩ Metric.ball V ε') := by
  intro hcv
  have hη : 0 < min ε ε' := lt_min hε hε'
  obtain ⟨δu, hδu, hbu⟩ := small_step V u hη
  obtain ⟨δw, hδw, hbw⟩ := small_step V w hη
  set τ : ℝ := min δu δw / 2 with hτ
  have hτ0 : 0 < τ := by have := lt_min hδu hδw; linarith
  have hτu : |τ| < δu := by
    rw [abs_of_pos hτ0]; have := min_le_left δu δw; have := lt_min hδu hδw; linarith
  have hτw : |τ| < δw := by
    rw [abs_of_pos hτ0]; have := min_le_right δu δw; have := lt_min hδu hδw; linarith
  have hPu := hbu τ hτu
  have hPw := hbw τ hτw
  have hsub1 : Metric.ball V (min ε ε') ⊆ Metric.ball V ε := Metric.ball_subset_ball (min_le_left _ _)
  have hsub2 : Metric.ball V (min ε ε') ⊆ Metric.ball V ε' := Metric.ball_subset_ball (min_le_right _ _)
  have hAu : cA V u w (V + τ • u) = τ := cA_Vu hc τ
  have hBu : cB V u w (V + τ • u) = 0 := cB_Vu τ
  have hAw : cA V u w (V + τ • w) = 0 := cA_Vw τ
  have hBw : cB V u w (V + τ • w) = τ := cB_Vw hc τ
  have hZu : V + τ • u ∈ Z ∩ Metric.ball V ε' := by
    have : V + τ • u ∈ Z ∩ Metric.ball V ε := by
      rw [hZ]
      refine ⟨?_, hsub1 hPu⟩
      intro h; rw [hBu] at h; exact lt_irrefl _ h.2
    exact ⟨this.1, hsub2 hPu⟩
  have hZw : V + τ • w ∈ Z ∩ Metric.ball V ε' := by
    have : V + τ • w ∈ Z ∩ Metric.ball V ε := by
      rw [hZ]
      refine ⟨?_, hsub1 hPw⟩
      intro h; rw [hAw] at h; exact lt_irrefl _ h.1
    exact ⟨this.1, hsub2 hPw⟩
  have hm := hcv hZu hZw (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmb : (1 / 2 : ℝ) • (V + τ • u) + (1 / 2 : ℝ) • (V + τ • w) ∈ Metric.ball V ε :=
    convex_ball V ε (hsub1 hPu) (hsub1 hPw) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmR : (1 / 2 : ℝ) • (V + τ • u) + (1 / 2 : ℝ) • (V + τ • w) ∈ Rcl V u w := by
    have : (1 / 2 : ℝ) • (V + τ • u) + (1 / 2 : ℝ) • (V + τ • w) ∈ Z ∩ Metric.ball V ε := ⟨hm.1, hmb⟩
    rw [hZ] at this
    exact this.1
  apply hmR
  rw [cA_comb V u w _ _ _ _ (by norm_num), cB_comb V u w _ _ _ _ (by norm_num), hAu, hBu, hAw, hBw]
  constructor <;> linarith

theorem angle_pos_lt_pi {u w : Plane} (hc : crs u w ≠ 0) :
    0 < InnerProductGeometry.angle u w ∧ InnerProductGeometry.angle u w < Real.pi := by
  constructor
  · refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) (fun h => ?_)
    obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h.symm
    apply hc
    have h0 : w 0 = r * u 0 := by rw [hr]; simp
    have h1 : w 1 = r * u 1 := by rw [hr]; simp
    unfold crs; rw [h0, h1]; ring
  · refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) (fun h => ?_)
    obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.1 h
    apply hc
    have h0 : w 0 = r * u 0 := by rw [hr]; simp
    have h1 : w 1 = r * u 1 := by rw [hr]; simp
    unfold crs; rw [h0, h1]; ring

/-- the proper-corner condition of `SimpleLoop`'s `hcorner` is `crs ≠ 0` for the two edge directions. -/
theorem crs_eq_neg_oriP (a V x : Plane) :
    crs (a - V) (x - V) = - Erdos634.Draft.LaczFormal4E.oriP a V x := by
  simp only [crs, Erdos634.Draft.LaczFormal4E.oriP, PiLp.sub_apply]
  ring

theorem crs_ne_of_oriP {a V x : Plane} (h : Erdos634.Draft.LaczFormal4E.oriP a V x ≠ 0) : crs (a - V) (x - V) ≠ 0 := by
  rw [crs_eq_neg_oriP]; exact neg_ne_zero.2 h

/-- **Bridge.** At a proper corner `V` (edge directions `u, w`, `crs u w ≠ 0`) of a closed regular region `Z` whose frontier near `V` is the two edge rays:
the angle `θ = ∠(u,w)` lies in `(0,π)`; `Z` is locally the closed sector of opening `θ` (the wedge) or the closed sector of opening `2π − θ` (the reflex side);
and "convex angle" in the sense of `VertOK` (clause CV) holds iff `Z` is locally the wedge of opening `θ < π`; it fails (for every radius) iff `Z` is locally the reflex sector. -/
theorem convex_angle_bridge {Z : Set Plane} (hZ : IsClosed Z) {V u w : Plane} (hc : crs u w ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hfr : frontier Z ∩ Metric.ball V ε = (Ray V u ∪ Ray V w) ∩ Metric.ball V ε) (hreg : V ∈ closure (interior Z)) :
    (0 < InnerProductGeometry.angle u w ∧ InnerProductGeometry.angle u w < Real.pi) ∧
    (Z ∩ Metric.ball V ε = Wc V u w ∩ Metric.ball V ε ∨ Z ∩ Metric.ball V ε = Rcl V u w ∩ Metric.ball V ε) ∧
    ((∃ ε' : ℝ, 0 < ε' ∧ Convex ℝ (Z ∩ Metric.ball V ε')) ↔ Z ∩ Metric.ball V ε = Wc V u w ∩ Metric.ball V ε) ∧
    ((¬ ∃ ε' : ℝ, 0 < ε' ∧ Convex ℝ (Z ∩ Metric.ball V ε')) ↔ Z ∩ Metric.ball V ε = Rcl V u w ∩ Metric.ball V ε) := by
  have hd := dichotomy hZ hc hε hfr hreg
  have hiff : (∃ ε' : ℝ, 0 < ε' ∧ Convex ℝ (Z ∩ Metric.ball V ε')) ↔ Z ∩ Metric.ball V ε = Wc V u w ∩ Metric.ball V ε := by
    constructor
    · rintro ⟨ε', hε', hcv⟩
      rcases hd with h | h
      · exact h
      · exact absurd hcv (Rcl_not_convex hc hε hε' h)
    · intro h
      refine ⟨ε, hε, ?_⟩
      rw [h]
      exact (convex_Wc V u w).inter (convex_ball V ε)
  refine ⟨angle_pos_lt_pi hc, hd, hiff, ?_⟩
  constructor
  · intro hn
    rcases hd with h | h
    · exact absurd (hiff.2 h) hn
    · exact h
  · intro h hex
    obtain ⟨ε', hε', hcv⟩ := hex
    exact Rcl_not_convex hc hε hε' h hcv

end Erdos634.Draft.Wk23ConvexAngleBridge

#print axioms Erdos634.Draft.Wk23ConvexAngleBridge.dichotomy
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge.Rcl_not_convex
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge.angle_pos_lt_pi
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge.crs_ne_of_oriP
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge.convex_angle_bridge
