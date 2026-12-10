import Mathlib
import Erdos634.Draft.LaczWrapRem23
import Erdos634.Draft.LaczWrap2ExtPts

/-!
# LaczWrap3: DCG 48 (2012), Remark 2.3, the SET-level "non-similar" clause (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (DCG 48 (2012), Remark 2.3), Beeson-Zhang.

`LaczWrapRem23` proved the printed non-similarity clause for polygons compared as cyclic vertex sequences (`PolySimVert`) and named
as blocker the passage from similarity of the FILLED polygons (`SimSet`) to a vertex correspondence.  `LaczWrap2ExtPts` closed the
hull lemma (`extremePoints_carrier`).  This file closes the passage:

* `sim_affine`, `sim_inj`, `sim_reflect_openSeg`, `sim_extreme`: a similarity `f` of the plane (`IsSim r f`) is `r` times an affine
  isometry (Mathlib `Isometry.affineIsometryOfStrictConvexSpace`), injective, and maps extreme points of `A` to extreme points of
  `f '' A`.
* `sim_cross`: `cross2 (f x - f y) (f u - f w) = k * cross2 (x - y) (u - w)` with a constant `k` (`k^2 = r^4`, so `k <> 0`): a
  similarity multiplies oriented areas by the constant `k = +- r^2`.
* `adj_of_oneside`: two vertices `p, q` of a strictly convex polygon with all other vertices strictly on one side of the line `pq`
  are adjacent.
* `cyc_const`: an injective self-map of the cycle `Fin M` (`M >= 3`) sending neighbours to neighbours is a rotation or a reflection.
* `simSet_dihedral`: `SimSet P.carrier Q.carrier -> PolySimVert P.v Q.v` (a dihedral vertex correspondence, hence equal `sideRatio`).
* `remark23_set`: for every `m >= 1` there is a continuum-indexed family of irregular fan tilings whose FILLED polygons are
  pairwise non-similar as sets (`SimSet`), the printed "different values of gamma lead to non-similar polygons".

Non-vacuity: `simSet_self` (the hypothesis `SimSet A A` holds with `f = id`), `simSet_dihedral_self` (the dihedral conclusion for the
triangle `P0` of `LaczWrap2ExtPts` against itself), `remark23_set_exists` (hypotheses `1 <= m`, an index in the range).
-/

open scoped Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z3
  Erdos634.Draft.LaczWrapRem23 Erdos634.Draft.LaczWrap2ExtPts Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
  Erdos634.RegionDissection Erdos634.Draft.L32FanN

namespace Erdos634.Draft.LaczWrap3Rem23Set

/-! ### similarities of the plane -/

theorem sim_inj {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) : Function.Injective f := by
  intro x y h
  have := hf.2 x y
  rw [h, dist_self] at this
  have h0 : dist x y = 0 := by
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hf.1.ne'
    · exact h
  exact dist_eq_zero.mp h0

/-- a similarity of ratio `r` is `r` times an affine isometry. -/
theorem sim_affine {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) :
    ∃ G : Plane →ᵃⁱ[ℝ] Plane, ∀ x, f x = r • G x := by
  have hi : Isometry (fun x => r⁻¹ • f x) := by
    refine Isometry.of_dist_eq (fun x y => ?_)
    rw [dist_smul₀, hf.2, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf.1), ← mul_assoc, inv_mul_cancel₀ hf.1.ne',
      one_mul]
  refine ⟨hi.affineIsometryOfStrictConvexSpace, fun x => ?_⟩
  rw [Isometry.affineIsometryOfStrictConvexSpace_apply hi x, smul_inv_smul₀ hf.1.ne']

theorem sim_reflect_openSeg {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) (a b x : Plane) (s t : ℝ) (hs : 0 < s)
    (ht : 0 < t) (hst : s + t = 1) (h : s • f a + t • f b = f x) : s • a + t • b = x := by
  obtain ⟨G, hG⟩ := sim_affine hf
  have h1 : s • G a + t • G b = G x := by
    have : r • (s • G a + t • G b) = r • G x := by
      rw [smul_add, smul_comm r s (G a), smul_comm r t (G b), ← hG a, ← hG b, ← hG x]
      exact h
    exact smul_right_injective Plane hf.1.ne' this
  have e : ∀ u v : Plane, s • u + t • v = AffineMap.lineMap v u s := by
    intro u v
    rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith]
    abel
  have h2 : G (s • a + t • b) = s • G a + t • G b := by
    rw [e a b, e (G a) (G b)]
    exact G.toAffineMap.apply_lineMap b a s
  apply G.injective
  rw [h2, h1]

theorem sim_extreme {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) {A B : Set Plane} (hAB : f '' A = B) {x : Plane}
    (hx : x ∈ A.extremePoints ℝ) : f x ∈ B.extremePoints ℝ := by
  rw [mem_extremePoints] at hx ⊢
  refine ⟨?_, ?_⟩
  · rw [← hAB]; exact Set.mem_image_of_mem f hx.1
  intro y hy z hz hseg
  rw [← hAB] at hy hz
  obtain ⟨a, ha, rfl⟩ := hy
  obtain ⟨b, hb, rfl⟩ := hz
  obtain ⟨s, t, hs, ht, hst, h⟩ := hseg
  have h' := sim_reflect_openSeg hf a b x s t hs ht hst h
  have := hx.2 a ha b hb ⟨s, t, hs, ht, hst, h'⟩
  exact ⟨by rw [this.1], by rw [this.2]⟩

theorem norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- A similarity multiplies oriented areas by a nonzero constant. -/
theorem sim_cross {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ x y u w : Plane, cross2 (f x - f y) (f u - f w) = k * cross2 (x - y) (u - w) := by
  obtain ⟨G, hG⟩ := sim_affine hf
  have h1 : ∀ x y : Plane, G.toAffineMap.linear (x - y) = G x - G y := by
    intro x y
    have := G.toAffineMap.linearMap_vsub x y
    rw [vsub_eq_sub, vsub_eq_sub] at this
    exact this
  have hLsub : ∀ x y : Plane, f x - f y = r • G.toAffineMap.linear (x - y) := by
    intro x y
    rw [hG x, hG y, ← smul_sub, h1 x y]
  have hdec : ∀ v : Plane, v = v 0 • mkPt 1 0 + v 1 • mkPt 0 1 := by
    intro v
    ext i
    fin_cases i <;> simp
  obtain ⟨a, ha⟩ : ∃ a : Plane, a = f (mkPt 1 0) - f 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Plane, b = f (mkPt 0 1) - f 0 := ⟨_, rfl⟩
  have ha' : a = r • G.toAffineMap.linear (mkPt 1 0) := by
    have := hLsub (mkPt 1 0) 0
    rw [sub_zero] at this
    rw [ha, this]
  have hb' : b = r • G.toAffineMap.linear (mkPt 0 1) := by
    have := hLsub (mkPt 0 1) 0
    rw [sub_zero] at this
    rw [hb, this]
  have hv : ∀ x y : Plane, f x - f y = (x - y) 0 • a + (x - y) 1 • b := by
    intro x y
    rw [hLsub x y, ha', hb']
    conv_lhs => rw [hdec (x - y)]
    rw [map_add, map_smul, map_smul, smul_add, smul_comm r ((x - y) 0), smul_comm r ((x - y) 1)]
  have hv0 : ∀ x y : Plane, (f x - f y) 0 = (x - y) 0 * a 0 + (x - y) 1 * b 0 := by
    intro x y; rw [hv x y]; simp
  have hv1 : ∀ x y : Plane, (f x - f y) 1 = (x - y) 0 * a 1 + (x - y) 1 * b 1 := by
    intro x y; rw [hv x y]; simp
  -- norms
  have nA : a 0 ^ 2 + a 1 ^ 2 = r ^ 2 := by
    rw [← norm_sq_plane, ha, ← dist_eq_norm, hf.2, mul_pow, dist_eq_norm, sub_zero, norm_sq_plane]
    simp
  have nB : b 0 ^ 2 + b 1 ^ 2 = r ^ 2 := by
    rw [← norm_sq_plane, hb, ← dist_eq_norm, hf.2, mul_pow, dist_eq_norm, sub_zero, norm_sq_plane]
    simp
  have nD : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 2 * r ^ 2 := by
    have e : a - b = f (mkPt 1 0) - f (mkPt 0 1) := by rw [ha, hb]; abel
    have n : ‖a - b‖ ^ 2 = 2 * r ^ 2 := by
      rw [e, ← dist_eq_norm, hf.2, mul_pow, dist_eq_norm, norm_sq_plane]
      simp <;> ring
    rw [norm_sq_plane] at n
    simpa using n
  have hD : a 0 * b 0 + a 1 * b 1 = 0 := by
    linear_combination (1 / 2 : ℝ) * nA + (1 / 2 : ℝ) * nB - (1 / 2 : ℝ) * nD
  have hk2 : (a 0 * b 1 - a 1 * b 0) ^ 2 = r ^ 2 * r ^ 2 := by
    linear_combination (b 0 ^ 2 + b 1 ^ 2) * nA + r ^ 2 * nB - (a 0 * b 0 + a 1 * b 1) * hD
  have hk : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro h0
    rw [h0] at hk2
    have : 0 < r ^ 2 * r ^ 2 := by have := hf.1; positivity
    nlinarith
  refine ⟨a 0 * b 1 - a 1 * b 0, hk, fun x y u w => ?_⟩
  unfold cross2
  rw [hv0 x y, hv1 x y, hv0 u w, hv1 u w]
  simp only [PiLp.sub_apply]
  ring

/-! ### vertices of a strictly convex polygon -/

theorem v_injective {M : ℕ} [NeZero M] (P : ConvPoly M) : Function.Injective P.v := by
  intro i j hij
  by_contra hne
  by_cases hj : j = i + 1
  · exact ee_ne_zero P P.three_le i (by show P.v (i + 1) - P.v i = 0; rw [← hj, hij, sub_self])
  · have hi : j ≠ i := fun h => hne h.symm
    have := P.left i j hi hj
    rw [← hij, sub_self, cross2_zero_right] at this
    exact lt_irrefl _ this

theorem succ_ne {M : ℕ} [NeZero M] (h3 : 3 ≤ M) (p : Fin M) : p + 1 ≠ p :=
  fun e => one_ne_zero3 h3 (add_left_cancel (a := p) (by rw [add_zero]; exact e))

theorem pred_ne {M : ℕ} [NeZero M] (h3 : 3 ≤ M) (p : Fin M) : p - 1 ≠ p :=
  fun e => one_ne_zero3 h3 (sub_eq_self.mp e)

/-- two vertices with all other vertices strictly on one side of their line are adjacent. -/
theorem adj_of_oneside {M : ℕ} [NeZero M] (Q : ConvPoly M) (p q : Fin M) (hpq : p ≠ q) (c : ℝ)
    (h : ∀ j, j ≠ p → j ≠ q → 0 < c * cross2 (Q.v q - Q.v p) (Q.v j - Q.v p)) : q = p + 1 ∨ p = q + 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 := Q.three_le
  have hn_q : p + 1 ≠ q := fun e => h1 e.symm
  have hm_q : p - 1 ≠ q := fun e => h2 (by rw [← e, sub_add_cancel])
  have X := h (p + 1) (succ_ne h3 p) hn_q
  have Y := h (p - 1) (pred_ne h3 p) hm_q
  have e1 := Q.left p q (Ne.symm hpq) h1
  have hqm : q ≠ p - 1 := fun e => hm_q e.symm
  have hqm1 : q ≠ p - 1 + 1 := by
    intro e; rw [sub_add_cancel] at e; exact hpq e.symm
  have e2 := Q.left (p - 1) q hqm hqm1
  rw [sub_add_cancel] at e2
  have hX : cross2 (Q.v q - Q.v p) (Q.v (p + 1) - Q.v p) = - cross2 (Q.v (p + 1) - Q.v p) (Q.v q - Q.v p) :=
    cross2_anti _ _
  have hY : cross2 (Q.v q - Q.v p) (Q.v (p - 1) - Q.v p) = cross2 (Q.v p - Q.v (p - 1)) (Q.v q - Q.v (p - 1)) := by
    unfold cross2; simp only [PiLp.sub_apply]; ring
  rw [hX] at X
  rw [hY] at Y
  have hc1 : c < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hc e1.le]
  have hc2 : 0 < c := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr hc) e2.le]
  linarith

/-- an injective map of the cycle sending neighbours to neighbours is a rotation or a reflection. -/
theorem cyc_const {M : ℕ} [NeZero M] (h3 : 3 ≤ M) (σ : Fin M → Fin M) (hinj : Function.Injective σ)
    (h : ∀ i, σ (i + 1) = σ i + 1 ∨ σ (i + 1) = σ i - 1) :
    (∀ i, σ (i + 1) = σ i + 1) ∨ (∀ i, σ (i + 1) = σ i - 1) := by
  have h2 : ∀ i : Fin M, i + 1 + 1 ≠ i := fun i e =>
    two_ne_zero3 h3 (add_left_cancel (a := i) (by rw [← add_assoc, add_zero]; exact e))
  have step : ∀ i, (σ (i + 1) = σ i + 1) ↔ (σ (i + 1 + 1) = σ (i + 1) + 1) := by
    intro i
    constructor
    · intro hp
      by_contra hn
      have h' := (h (i + 1)).resolve_left hn
      apply h2 i
      apply hinj
      rw [h', hp, add_sub_cancel_right]
    · intro hp
      by_contra hn
      have h' := (h i).resolve_left hn
      apply h2 i
      apply hinj
      rw [hp, h', sub_add_cancel]
  have chain : ∀ n : ℕ, (σ ((n : Fin M) + 1) = σ (n : Fin M) + 1) ↔ (σ (0 + 1) = σ 0 + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; exact (step _).symm.trans ih
  by_cases h0 : σ (0 + 1) = σ 0 + 1
  · left
    intro i
    have := (chain i.val).mpr h0
    rwa [Fin.cast_val_eq_self] at this
  · right
    intro i
    have hn : ¬ σ (i + 1) = σ i + 1 := by
      have := chain i.val
      rw [Fin.cast_val_eq_self] at this
      exact fun hh => h0 (this.mp hh)
    exact (h i).resolve_left hn

/-- **Similar filled strictly convex polygons have a dihedral vertex correspondence.** -/
theorem simSet_dihedral {M : ℕ} [NeZero M] (P Q : ConvPoly M) (h : SimSet P.carrier Q.carrier) :
    PolySimVert P.v Q.v := by
  obtain ⟨r, f, hf, hfA⟩ := h
  have h3 := P.three_le
  have hext : ∀ i, ∃ j, Q.v j = f (P.v i) := by
    intro i
    have hx : P.v i ∈ P.carrier.extremePoints ℝ := by
      rw [extremePoints_carrier P]; exact ⟨i, rfl⟩
    have := sim_extreme hf hfA hx
    rw [extremePoints_carrier Q] at this
    exact this
  choose σ hσ using hext
  have hinj : Function.Injective σ := by
    intro i j hij
    apply v_injective P
    apply sim_inj hf
    rw [← hσ i, ← hσ j, hij]
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hinj
  obtain ⟨k, hk, hcr⟩ := sim_cross hf
  have hadj : ∀ i, σ (i + 1) = σ i + 1 ∨ σ i = σ (i + 1) + 1 := by
    intro i
    refine adj_of_oneside Q (σ i) (σ (i + 1)) ?_ k ?_
    · intro e
      exact succ_ne h3 i (hinj e).symm
    · intro j' hj1 hj2
      obtain ⟨j, rfl⟩ := hbij.2 j'
      have hji : j ≠ i := fun e => hj1 (by rw [e])
      have hji1 : j ≠ i + 1 := fun e => hj2 (by rw [e])
      rw [hσ (i + 1), hσ i, hσ j, hcr]
      have := P.left i j hji hji1
      have hk2 : 0 < k * k := mul_self_pos.mpr hk
      rw [← mul_assoc]
      exact mul_pos hk2 this
  have hadj' : ∀ i, σ (i + 1) = σ i + 1 ∨ σ (i + 1) = σ i - 1 := by
    intro i
    rcases hadj i with e | e
    · exact Or.inl e
    · exact Or.inr (eq_sub_of_add_eq e.symm)
  have hcyc := cyc_const h3 σ hinj hadj'
  exact ⟨r, f, σ, hf, ⟨hbij, hcyc⟩, fun i => (hσ i).symm⟩

/-- control: the hypothesis `SimSet A A` holds (identity). -/
theorem simSet_self (A : Set Plane) : SimSet A A :=
  ⟨1, id, ⟨one_pos, fun x y => by simp⟩, Set.image_id _⟩

/-- control: the dihedral conclusion for the triangle of `LaczWrap2ExtPts` against itself, obtained through `simSet_dihedral`. -/
theorem simSet_dihedral_self : PolySimVert P0.v P0.v :=
  simSet_dihedral P0 P0 (simSet_self _)

open Cardinal in
/-- **DCG 48 (2012), Remark 2.3, with the non-similarity clause for the FILLED polygons** (`N = m + 2 >= 3`): continuum many convex
`N`-gons, each with an irregular tiling by `m = N - 2` congruent triangles, pairwise non-similar as sets (`SimSet`, a similarity of
the plane carrying one filled polygon onto the other). -/
theorem remark23_set (m : ℕ) (hm : 1 ≤ m) :
    ∃ F : Set.Ioo (0 : ℝ) (Real.pi / (m + 3)) → PolyTiling m (m + 2),
      (∀ g, ∃ idx : Fin m → Equiv.Perm (Fin 3), (F g).P.v = Erdos634.Draft.L32FanN.fanV m g.1 ∧
          (∀ i v, angleAt (F g).C.model (idx i v) = angleAt ((F g).C.tile i) v) ∧ IrregularIdx (F g).C idx) ∧
      (∀ g g', SimSet (F g).P.carrier (F g').P.carrier → g = g') ∧
      (∀ g g', SimSet (F g).C.region (F g').C.region → g = g') ∧
      Cardinal.mk (Set.Ioo (0 : ℝ) (Real.pi / (m + 3))) = Cardinal.continuum := by
  obtain ⟨F, hF1, hF2, hF3⟩ := remark23_printed m hm
  refine ⟨F, hF1, fun g g' h => hF2 g g' (simSet_dihedral _ _ h), fun g g' h => ?_, hF3⟩
  rw [(F g).region_eq, (F g').region_eq] at h
  exact hF2 g g' (simSet_dihedral _ _ h)

/-- non-vacuity: `1 <= m` and an index in the range exist. -/
theorem remark23_set_exists : ∃ g : ℝ, g ∈ Set.Ioo (0 : ℝ) (Real.pi / ((1 : ℕ) + 3)) := remark23_exists

end Erdos634.Draft.LaczWrap3Rem23Set

#print axioms Erdos634.Draft.LaczWrap3Rem23Set.sim_extreme
#print axioms Erdos634.Draft.LaczWrap3Rem23Set.sim_cross
#print axioms Erdos634.Draft.LaczWrap3Rem23Set.adj_of_oneside
#print axioms Erdos634.Draft.LaczWrap3Rem23Set.cyc_const
#print axioms Erdos634.Draft.LaczWrap3Rem23Set.simSet_dihedral
#print axioms Erdos634.Draft.LaczWrap3Rem23Set.simSet_dihedral_self
#print axioms Erdos634.Draft.LaczWrap3Rem23Set.remark23_set
#print axioms Erdos634.Draft.LaczWrap3Rem23Set.remark23_set_exists
