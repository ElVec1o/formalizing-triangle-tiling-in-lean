import Mathlib
import Erdos634.Draft.L32FanNF
import Erdos634.Draft.LaczFormal9z3

/-!
# LaczWrap 1: DCG 48 (2012), Remark 2.3, the printed "non-similar" clause (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (DCG 48 (2012), Remark 2.3), Beeson-Zhang.  Glue over `L32FanNF.remark23_general` (statement-match read
READ_LACZ_A-Rem2.3_2026-11-21.md: the print's "non-similar" clause was only stated as injectivity of `sideRatio`).

What is proved.  Polygons are compared as cyclic vertex sequences (the standard meaning of "similar polygons" for vertex-labelled
polygons): `PolySimVert r f tau v w` says that `f` is a plane map scaling all distances by `r > 0` (`IsSim r f`) and `tau` is a
dihedral relabelling of the `M` vertices (a cyclic shift, or a reversal composed with a shift; bijective, preserving or reversing the
cyclic order) with `f (v i) = w (tau i)`.
* `sr_scale`, `sides_perm_scale`: the ratio (shortest side)/(longest side) is unchanged by such a map (a similarity invariant).
* `fan_sim_imp_eq`: if the fan polygons `fanV m g`, `fanV m g'` (g, g' in (0, pi/(m+3))) are similar in this sense then `g = g'`.
* `remark23_printed`: for every `m >= 1` (N = m+2 >= 3) there is a family `F` of `PolyTiling m (m+2)`s indexed by the continuum set
  `Ioo 0 (pi/(m+3))`, each an irregular tiling by `m` triangles of the fan polygon, such that two members are similar (in the sense
  above) only if the indices are equal; the index set has cardinality continuum.
* Non-vacuity: `fan_self_sim` (the relation holds for g = g', f = id, tau = id) and `remark23_exists` (the hypotheses hold, m = 1,
  g = 1 is in the index set).

What is NOT proved (named blocker): similarity of the filled polygons as SETS (`SimSet A B`) is not shown to imply a vertex
correspondence; that needs `extremePoints (carrier) = range v` for `ConvPoly.carrier` (defined by half-planes, no hull lemma in
the project).  The vertex-level reading is the print's "different values of gamma lead to non-similar polygons".
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z3 Erdos634.Draft.L32FanN
  Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG Erdos634.RegionDissection

namespace Erdos634.Draft.LaczWrapRem23

/-- A dihedral relabelling of the cyclic order of `Fin M` (a cyclic shift, or a reversal): bijective, and either every step goes
forward or every step goes backward. -/
def DihedralRel {M : ℕ} [NeZero M] (τ : Fin M → Fin M) : Prop :=
  Function.Bijective τ ∧ ((∀ i, τ (i + 1) = τ i + 1) ∨ (∀ i, τ (i + 1) = τ i - 1))

/-- `w` is a similar copy of the vertex sequence `v`: a similarity `f` of ratio `r` and a dihedral relabelling `τ`. -/
def PolySimVert {M : ℕ} [NeZero M] (v w : Fin M → Plane) : Prop :=
  ∃ (r : ℝ) (f : Plane → Plane) (τ : Fin M → Fin M), IsSim r f ∧ DihedralRel τ ∧ ∀ i, f (v i) = w (τ i)

theorem sr_scale {M : ℕ} [NeZero M] (s s' : Fin M → ℝ) (r : ℝ) (hr : 0 < r) (σ : Equiv.Perm (Fin M))
    (h : ∀ i, s' (σ i) = r * s i) :
    (Finset.univ.inf' Finset.univ_nonempty s') / (Finset.univ.sup' Finset.univ_nonempty s') =
      (Finset.univ.inf' Finset.univ_nonempty s) / (Finset.univ.sup' Finset.univ_nonempty s) := by
  have hinf : Finset.univ.inf' Finset.univ_nonempty s' = r * Finset.univ.inf' Finset.univ_nonempty s := by
    apply le_antisymm
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin M)) s
      calc Finset.univ.inf' Finset.univ_nonempty s' ≤ s' (σ i) := Finset.inf'_le _ (Finset.mem_univ _)
        _ = r * Finset.univ.inf' Finset.univ_nonempty s := by rw [h, hi]
    · apply Finset.le_inf'
      intro j _
      have := h (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ _)) hr.le
  have hsup : Finset.univ.sup' Finset.univ_nonempty s' = r * Finset.univ.sup' Finset.univ_nonempty s := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      have := h (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ _)) hr.le
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin M)) s
      calc r * Finset.univ.sup' Finset.univ_nonempty s = s' (σ i) := by rw [h, hi]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty s' := Finset.le_sup' _ (Finset.mem_univ _)
  rw [hinf, hsup, mul_div_mul_left _ _ hr.ne']

/-- the sides of a similar copy are the sides of the original, permuted and scaled by `r`. -/
theorem sides_perm_scale {M : ℕ} [NeZero M] (v w : Fin M → Plane) (r : ℝ) (f : Plane → Plane) (hf : IsSim r f)
    (τ : Fin M → Fin M) (hτ : DihedralRel τ) (hv : ∀ i, f (v i) = w (τ i)) :
    ∃ σ : Equiv.Perm (Fin M), ∀ i, dist (w (σ i)) (w (σ i + 1)) = r * dist (v i) (v (i + 1)) := by
  rcases hτ with ⟨hb, hc | hc⟩
  · refine ⟨Equiv.ofBijective τ hb, fun i => ?_⟩
    show dist (w (τ i)) (w (τ i + 1)) = _
    rw [← hc i, ← hv i, ← hv (i + 1), hf.2]
  · refine ⟨(Equiv.addRight (1 : Fin M)).trans (Equiv.ofBijective τ hb), fun i => ?_⟩
    show dist (w (τ (i + 1))) (w (τ (i + 1) + 1)) = _
    have e : τ (i + 1) + 1 = τ i := by rw [hc i]; exact sub_add_cancel _ _
    rw [e, ← hv i, ← hv (i + 1), hf.2, dist_comm]

/-- The ratio shortest side / longest side of a vertex sequence. -/
noncomputable def sideRatioV {M : ℕ} [NeZero M] (v : Fin M → Plane) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M => dist (v i) (v (i + 1)))) /
    (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M => dist (v i) (v (i + 1))))

/-- `sideRatioV` is a similarity invariant. -/
theorem sideRatioV_sim {M : ℕ} [NeZero M] {v w : Fin M → Plane} (h : PolySimVert v w) : sideRatioV w = sideRatioV v := by
  obtain ⟨r, f, τ, hf, hτ, hv⟩ := h
  obtain ⟨σ, hσ⟩ := sides_perm_scale v w r f hf τ hτ hv
  exact sr_scale _ _ r hf.1 σ hσ

theorem sideRatio_eq_V (m : ℕ) (γ : ℝ) : L32FanN.sideRatio m γ = sideRatioV (fanV m γ) := rfl

/-- If two fan polygons are similar (as vertex sequences up to a dihedral relabelling) their apex angles coincide. -/
theorem fan_sim_imp_eq (m : ℕ) (hm : 1 ≤ m) {g g' : ℝ} (hg : g ∈ Set.Ioo (0 : ℝ) (Real.pi / (m + 3)))
    (hg' : g' ∈ Set.Ioo (0 : ℝ) (Real.pi / (m + 3))) (h : PolySimVert (fanV m g) (fanV m g')) : g = g' := by
  have e := sideRatioV_sim h
  have h2 : L32FanN.sideRatio m g = L32FanN.sideRatio m g' := by
    rw [sideRatio_eq_V, sideRatio_eq_V]; exact e.symm
  have inj := sideRatio_injective m hm
  have h3 : (⟨g, hg⟩ : Set.Ioo (0 : ℝ) (Real.pi / (m + 3))) = ⟨g', hg'⟩ := inj h2
  exact congrArg Subtype.val h3

/-- control: the relation is reflexive (so the hypothesis of `fan_sim_imp_eq` is satisfiable). -/
theorem fan_self_sim (m : ℕ) (g : ℝ) : PolySimVert (fanV m g) (fanV m g) :=
  ⟨1, id, id, ⟨one_pos, fun x y => by simp⟩, ⟨Function.bijective_id, Or.inl fun _ => rfl⟩, fun _ => rfl⟩

/-- control: a nontrivial relabelling (a rotation by one step) is a `DihedralRel`, and the reversal `i ↦ -i` too. -/
theorem dihedral_rot (M : ℕ) [NeZero M] : DihedralRel (fun i : Fin M => i + 1) :=
  ⟨(Equiv.addRight (1 : Fin M)).bijective, Or.inl fun _ => rfl⟩

theorem dihedral_neg (M : ℕ) [NeZero M] : DihedralRel (fun i : Fin M => -i) :=
  ⟨(Equiv.neg (Fin M)).bijective, Or.inr fun i => by show -(i + 1) = -i - 1; rw [neg_add, sub_eq_add_neg]⟩

open Cardinal in
/-- **DCG 48 (2012), Remark 2.3, as printed** (`N = m + 2 >= 3`): continuum many pairwise non-similar convex `N`-gons, each with an
irregular tiling by `m = N - 2` congruent triangles. -/
theorem remark23_printed (m : ℕ) (hm : 1 ≤ m) :
    ∃ F : Set.Ioo (0 : ℝ) (Real.pi / (m + 3)) → PolyTiling m (m + 2),
      (∀ g, ∃ idx : Fin m → Equiv.Perm (Fin 3), (F g).P.v = fanV m g.1 ∧
          (∀ i v, angleAt (F g).C.model (idx i v) = angleAt ((F g).C.tile i) v) ∧ IrregularIdx (F g).C idx) ∧
      (∀ g g', PolySimVert (F g).P.v (F g').P.v → g = g') ∧
      Cardinal.mk (Set.Ioo (0 : ℝ) (Real.pi / (m + 3))) = Cardinal.continuum := by
  have key := (remark23_general m hm).1
  have ex : ∀ g : Set.Ioo (0 : ℝ) (Real.pi / (m + 3)), ∃ (T : PolyTiling m (m + 2)) (idx : Fin m → Equiv.Perm (Fin 3)),
      T.P.v = fanV m g.1 ∧ (∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v) ∧ IrregularIdx T.C idx := by
    intro g
    obtain ⟨hg0, hg1⟩ := fan_cond m hm g.2
    exact key g.1 hg0 hg1
  choose F idx hF using ex
  refine ⟨F, fun g => ⟨idx g, (hF g).1, (hF g).2.1, (hF g).2.2⟩, fun g g' h => ?_, ?_⟩
  · rw [(hF g).1, (hF g').1] at h
    exact Subtype.ext (fan_sim_imp_eq m hm g.2 g'.2 h)
  · have : (0 : ℝ) < Real.pi / (m + 3) := by positivity
    exact Cardinal.mk_Ioo_real this

/-- non-vacuity: the hypothesis `1 <= m` and an index in the range exist (m = 1, g = 1 < pi/4). -/
theorem remark23_exists : ∃ g : ℝ, g ∈ Set.Ioo (0 : ℝ) (Real.pi / ((1 : ℕ) + 3)) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  nlinarith [Real.pi_gt_three]

end Erdos634.Draft.LaczWrapRem23

#print axioms Erdos634.Draft.LaczWrapRem23.sr_scale
#print axioms Erdos634.Draft.LaczWrapRem23.sides_perm_scale
#print axioms Erdos634.Draft.LaczWrapRem23.fan_sim_imp_eq
#print axioms Erdos634.Draft.LaczWrapRem23.fan_self_sim
#print axioms Erdos634.Draft.LaczWrapRem23.dihedral_rot
#print axioms Erdos634.Draft.LaczWrapRem23.dihedral_neg
#print axioms Erdos634.Draft.LaczWrapRem23.remark23_printed
#print axioms Erdos634.Draft.LaczWrapRem23.remark23_exists
