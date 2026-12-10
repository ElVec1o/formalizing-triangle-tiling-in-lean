import Erdos634.Draft.Wk35FanE
import Erdos634.Draft.LaczFormalIIcIsoWitM
import Erdos634.Draft.LaczFormal9z6

/-!
# Wk35VII: DCG 48 (2012), Theorem 2.1, case (vii), existence for every regular `M`-gon

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (vii) and its existence proof, p. 336:
"Connecting the center of A with the vertices we obtain a tiling of A into congruent triangles of angles alpha, beta, gamma.
Then we can label the angles (pi/2) - (pi/N) of the triangles with alpha and beta in such a way that we obtain a regular tiling").

PRINTED STATEMENT (p. 335, sentence before (i)): in each case (with the possible exception of (ix)), whenever the polygon `A` and the angles
`alpha, beta, gamma` satisfy the conditions of the case, `A` has a regular tiling with congruent triangles of angles `alpha, beta, gamma`.
Case (vii): `A` is a regular `N`-gon, `alpha = beta = pi/2 - pi/N`, `gamma = 2 pi/N`.

LEAN (`thm21_exist_vii`): `P : ConvPoly M` (strictly convex, counterclockwise) with all sides equal and all angles equal, and reals
`α β γ` with `α = β = π/2 - π/M`, `γ = 2π/M`: there is a `PolyTiling M M` of `P` (`T.P = P`; the region of the dissection is the carrier of `P`) which is
`RegularPQ` (at every point the number of tile corners labelled `α` equals the number labelled `β`) and whose model has the angles `α, β, γ` at the vertices
`0, 1, 2`.  Hypotheses are satisfiable: `thm21_exist_vii_oct` (regular octagon).  Construction: the `M` triangles `(V_k, V_{k+1}, centre)` (files `Wk35Fan*`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Thm21 Erdos634.RegionDissection
  Erdos634.TilePlacement

namespace Erdos634.Draft.Wk35

section
variable {M : ℕ} [NeZero M]

/-- the fan dissection of a regular polygon from its centre. -/
noncomputable def fanDiss (hM : 3 ≤ M) {o0 o1 w0 w1 : ℝ} (hw : 0 < w0 ^ 2 + w1 ^ 2) (P : ConvPoly M)
    (hv : ∀ k : Fin M, P.v k = mkPt (FX M o0 w0 w1 k.val) (FY M o1 w0 w1 k.val)) : CongruentRegionDissection M where
  region := P.carrier
  tile := fun k => fanTile M o0 o1 w0 w1 hM hw k.val
  covers := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact fanTile_sub hM hw P hv i.val i.isLt hi
    · intro hx
      obtain ⟨k, hk, hxk⟩ := fanTile_cover hM hw P hv x hx
      exact ⟨⟨k, hk⟩, hxk⟩
  interiors_disjoint := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact fanTile_disj_lt M o0 o1 w0 w1 hM hw i.val j.val h j.isLt
    · exact (fanTile_disj_lt M o0 o1 w0 w1 hM hw j.val i.val h i.isLt).symm
  model := fanTile M o0 o1 w0 w1 hM hw 0
  tiles_congruent := fun k => fanTile_cong M o0 o1 w0 w1 hM hw k.val

theorem pts_shift (hM : 3 ≤ M) {o0 o1 w0 w1 : ℝ} (hw : 0 < w0 ^ 2 + w1 ^ 2) (k : Fin M) :
    (fanTile M o0 o1 w0 w1 hM hw (k + 1 : Fin M).val).pts 0 = (fanTile M o0 o1 w0 w1 hM hw k.val).pts 1 := by
  show mkPt (FX M o0 w0 w1 (k + 1 : Fin M).val) (FY M o1 w0 w1 (k + 1 : Fin M).val) =
    mkPt (FX M o0 w0 w1 (k.val + 1)) (FY M o1 w0 w1 (k.val + 1))
  rcases val_succ hM k with ⟨h, -⟩ | ⟨h, h'⟩
  · rw [h]
  · rw [h, h']
    have e1 := FX_per M o0 w0 w1 (by omega) 0
    have e2 := FY_per M o1 w0 w1 (by omega) 0
    simp only [zero_add] at e1 e2
    rw [e1, e2]

/-- **the fan labelling is regular**: the corner `α` at `V_k` of tile `k` and the corner `β` at `V_{k+1}` of tile `k` pair up around each vertex. -/
theorem fanDiss_regular (hM : 3 ≤ M) {o0 o1 w0 w1 : ℝ} (hw : 0 < w0 ^ 2 + w1 ^ 2) (P : ConvPoly M)
    (hv : ∀ k : Fin M, P.v k = mkPt (FX M o0 w0 w1 k.val) (FY M o1 w0 w1 k.val)) :
    RegularPQ (fanDiss hM hw P hv) := by
  refine ⟨fun _ => 1, fun i v => ?_, fun X => ?_⟩
  · have a0 := fanTile_angles M o0 o1 w0 w1 hM hw 0
    have ai := fanTile_angles M o0 o1 w0 w1 hM hw i.val
    show angleAt (fanTile M o0 o1 w0 w1 hM hw 0) ((1 : Equiv.Perm (Fin 3)) v) = angleAt (fanTile M o0 o1 w0 w1 hM hw i.val) v
    simp only [Equiv.Perm.coe_one, id_eq]
    fin_cases v
    · exact a0.2.1.trans ai.2.1.symm
    · exact a0.2.2.trans ai.2.2.symm
    · exact a0.1.trans ai.1.symm
  · unfold cntR
    refine Finset.card_nbij' (fun x => (x.1 - 1, (1 : Fin 3))) (fun x => (x.1 + 1, (0 : Fin 3))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      rw [h2] at h1
      refine ⟨?_, trivial⟩
      have := pts_shift hM (o0 := o0) (o1 := o1) hw (x.1 - 1)
      rw [sub_add_cancel] at this
      show (fanTile M o0 o1 w0 w1 hM hw (x.1 - 1).val).pts 1 = X
      rw [← this]; exact h1
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      rw [h2] at h1
      refine ⟨?_, trivial⟩
      show (fanTile M o0 o1 w0 w1 hM hw (x.1 + 1).val).pts 0 = X
      rw [pts_shift hM (o0 := o0) (o1 := o1) hw x.1]; exact h1
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
      obtain ⟨i, k⟩ := x
      simp only at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      subst h2
      exact Prod.ext (sub_add_cancel i 1) rfl
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
      obtain ⟨i, k⟩ := x
      simp only at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      subst h2
      exact Prod.ext (add_sub_cancel_right i 1) rfl

/-- **Theorem 2.1, existence in case (vii), as printed**: a regular `M`-gon with `α = β = π/2 - π/M`, `γ = 2π/M` has a regular tiling by congruent triangles
of angles `α, β, γ`. -/
theorem thm21_exist_vii (P : ConvPoly M) (hside : ∀ i, P.side i = P.side 0) (hang : ∀ i, P.angle i = P.angle 0)
    (α β γ : ℝ) (hα : α = Real.pi / 2 - Real.pi / M) (hβ : β = Real.pi / 2 - Real.pi / M) (hγ : γ = 2 * Real.pi / M) :
    ∃ T : PolyTiling M M, T.P = P ∧ RegularPQ T.C ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = γ ∧ Concl7 T.C T.P := by
  have hM := P.three_le
  obtain ⟨o0, o1, w0, w1, hw, hv⟩ := reg_struct P hside hang
  refine ⟨⟨fanDiss hM hw P hv, P, rfl⟩, rfl, fanDiss_regular hM hw P hv, ?_⟩
  have a0 := fanTile_angles M o0 o1 w0 w1 hM hw 0
  have e0 : angleAt (fanDiss hM hw P hv).model 0 = Real.pi / 2 - Real.pi / M := a0.2.1
  have e1 : angleAt (fanDiss hM hw P hv).model 1 = Real.pi / 2 - Real.pi / M := a0.2.2
  have e2 : angleAt (fanDiss hM hw P hv).model 2 = 2 * Real.pi / M := a0.1
  refine ⟨by rw [e0, hα], by rw [e1, hβ], by rw [e2, hγ], hside, hang, ?_, ?_, ?_⟩
  · show angleAt (fanDiss hM hw P hv).model 0 = angleAt (fanDiss hM hw P hv).model 1
    rw [e0, e1]
  · show angleAt (fanDiss hM hw P hv).model 0 = Real.pi / 2 - Real.pi / M
    exact e0
  · show angleAt (fanDiss hM hw P hv).model 2 = 2 * Real.pi / M
    exact e2

end

/-- the hypotheses of `thm21_exist_vii` are satisfiable: the regular octagon (`M = 8`, `α = β = 3π/8`, `γ = π/4`). -/
theorem thm21_exist_vii_oct :
    ∃ T : PolyTiling 8 8, T.P = Erdos634.Draft.LaczFormal.IsoWit.oct ∧ RegularPQ T.C ∧
      angleAt T.C.model 0 = Real.pi / 2 - Real.pi / 8 ∧ angleAt T.C.model 1 = Real.pi / 2 - Real.pi / 8 ∧
      angleAt T.C.model 2 = 2 * Real.pi / 8 ∧ Concl7 T.C T.P := by
  have h := Erdos634.Laczkovich9z6.regNgon_oct
  exact thm21_exist_vii Erdos634.Draft.LaczFormal.IsoWit.oct h.1 h.2 _ _ _ rfl rfl rfl

/-- negative control: the conclusion `Concl7` forces regularity of the polygon, so the hypotheses of `thm21_exist_vii` cannot be weakened to a
non-regular polygon (for instance a rectangle that is not a square has unequal sides). -/
theorem concl7_forces_regular {N M : ℕ} [NeZero M] (C : CongruentRegionDissection N) (P : ConvPoly M) (h : Concl7 C P) :
    (∀ i, P.side i = P.side 0) ∧ (∀ i, P.angle i = P.angle 0) := ⟨h.1, h.2.1⟩

end Erdos634.Draft.Wk35

#print axioms Erdos634.Draft.Wk35.thm21_exist_vii
#print axioms Erdos634.Draft.Wk35.thm21_exist_vii_oct
#print axioms Erdos634.Draft.Wk35.fanDiss_regular
