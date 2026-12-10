import Erdos634.Draft.LaczFormalRG4Bal
import Erdos634.Draft.LaczFormalRG4CaseIV
import Erdos634.Draft.LaczFormalRG4Wit
import Erdos634.Draft.Wk77D

/-!
# Wk78B: Laczkovich DCG 48 (2012), Lemma 8.1 (i), (ii), (iii), as one statement

Setting of Sect. 8.1: a regular tiling of the convex polygon `A` by congruent triangles, `gamma = pi/3`, and `a` not a linear
combination of `b, c` with nonnegative rational coefficients.  `idx` is the angle-preserving vertex correspondence (types of the
tile corners) and the corner counts are regular (`#alpha = #beta` at every point).  `Gamma_a ∪ Gamma_k` is `RG.GEset`.
"Normal" at `V`: `#alpha = #beta = #gamma` (for a boundary point that is not a vertex of `A` all three are `1`).

What was new here: (iii), and the assembly.  (i), (ii) are `RG.lemma81_i'`, `RG.lemma81_ii'`.

Witness: the 4-tile parallelogram of `Wk77D` (tile `(wA, 1, 2)`), which has a boundary vertex that is not a vertex of `A`.
Its graph `Gamma_a ∪ Gamma_k` is EMPTY (`F4_GE_empty`): (i), (ii) are witnessed only by the empty graph.  No regular tiling with a
nonempty `Gamma_a ∪ Gamma_k` is known (register item CT4).

Credit: Laczkovich (DCG 48 (2012), Lemma 8.1), Beeson, Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.  NOTE, UNAUDITED.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21
  Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.Wk78

variable {N M : ℕ} [NeZero M]

/-- A tile has the point `V` as at most one vertex, so three corners of one type at `V` lie on three different tiles. -/
theorem corner_tile_injective (D : CongruentRegionDissection N) {V : Plane} {x y : Fin N × Fin 3}
    (hx : (D.tile x.1).pts x.2 = V) (hy : (D.tile y.1).pts y.2 = V) (h : x.1 = y.1) : x = y := by
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := y
  simp only at h hx hy
  subst h
  have : (D.tile i).pts k = (D.tile i).pts l := hx.trans hy.symm
  rw [(D.tile i).indep.injective this]

/-- **Lemma 8.1 (iii)** in Case IV form: a tiling vertex of the boundary of `A` that is not a vertex of `A` carries exactly one corner of
each type. -/
theorem lemma81_iii' (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (h : CaseIV D idx) {V : Plane} (hvert : ∃ j k, (D.tile j).pts k = V)
    (hbd : V ∉ interior D.region) (hnotv : ∀ k : Fin M, V ≠ P.v k) :
    RG.cnt D idx V 0 = 1 ∧ RG.cnt D idx V 1 = 1 ∧ RG.cnt D idx V 2 = 1 := by
  classical
  rcases point_cases D.toRegionDissection P hreg hvert with hi | ⟨i, t, ht0, ht1, hVt⟩ | ⟨k, hVk⟩
  · exact absurd hi hbd
  swap
  · exact absurd hVk (hnotv _)
  have hnoGa : ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) V H' :=
    fun H' hE => lemma81_ii' D P hreg idx h hbd (Or.inl hE)
  have hnoGk : ∀ Z, ¬ GkEdge D.toRegionDissection idx V Z :=
    fun Z hE => lemma81_ii' D P hreg idx h hbd (Or.inr hE)
  obtain ⟨pT, F, s1, s2, s3, -, -, -, hdist, -, -⟩ :=
    edge_vertex_data D P hreg idx h i ht0 ht1 hVt hvert hnoGa hnoGk
  obtain ⟨-, -, -, -, -, -, hcls, hcard⟩ := edge_fan_counts D P hreg idx h i ht0 ht1 hVt hvert
  rcases hcls with ⟨-, -, e2⟩ | h111
  swap
  · exact h111
  exfalso
  -- three corners of type 2 lie on three distinct tiles, which are all the tiles of the fan; so all fan corners have type 2
  have hmem : ∀ x ∈ Finset.univ.filter (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2 = V ∧ idx p.1 p.2 = 2),
      (D.tile x.1).pts x.2 = V ∧ idx x.1 x.2 = 2 := fun x hx => (Finset.mem_filter.mp hx).2
  set S := Finset.univ.filter (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2 = V ∧ idx p.1 p.2 = 2) with hS
  have hScard : S.card = 3 := e2
  have hin : ∀ x ∈ S, V ∈ (D.tile x.1).carrier := fun x hx => vertex_mem (hmem x hx).1
  let g : ↥S → AtV D.toRegionDissection V := fun x => ⟨x.1.1, hin x.1 x.2⟩
  have ginj : Function.Injective g := by
    intro x y hxy
    have h1 : x.1.1 = y.1.1 := congrArg (fun z : AtV D.toRegionDissection V => z.1) hxy
    exact Subtype.ext (corner_tile_injective D (hmem _ x.2).1 (hmem _ y.2).1 h1)
  have gbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨ginj, by rw [Fintype.card_coe, hScard, hcard]⟩
  have hcor : ∀ s : AtV D.toRegionDissection V, ∃ k, (D.tile s.1).pts k = V ∧ idx s.1 k = 2 := by
    intro s
    obtain ⟨x, hx⟩ := gbij.2 s
    have h1 : x.1.1 = s.1 := congrArg (fun z : AtV D.toRegionDissection V => z.1) hx
    exact ⟨x.1.2, h1 ▸ (hmem _ x.2).1, h1 ▸ (hmem _ x.2).2⟩
  obtain ⟨k1, a1, b1⟩ := hcor s1
  obtain ⟨k2, a2, b2⟩ := hcor s2
  obtain ⟨k3, a3, b3⟩ := hcor s3
  exact (hdist k1 k2 k3 a1 a2 a3).1 (b1.trans b2.symm)

/-- **Laczkovich, DCG 48 (2012), Lemma 8.1.**  Regular tiling of a convex polygon, `gamma = pi/3`, `a` not a nonnegative rational
combination of `b, c`.  (i) at every vertex the out-degree of `Gamma_a ∪ Gamma_k` equals the in-degree; (ii) no edge of
`Gamma_a ∪ Gamma_k` starts from the boundary of `A`; (iii) every vertex on the boundary of `A` which is not a vertex of `A` is normal. -/
theorem lemma81_printed (T : PolyTiling N M) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v)
    (hregc : ∀ X, cntR T.C idx X 0 = cntR T.C idx X 1)
    (hγ : angleAt T.C.model 2 = Real.pi / 3)
    (hnc : NotComb (slen T.C 0) (slen T.C 1) (slen T.C 2)) :
    (∀ v : ↥(vtxSet T.C.toRegionDissection),
        ((GEset T.C idx).filter fun e => e.1 = v).card = ((GEset T.C idx).filter fun e => e.2 = v).card) ∧
    (∀ X H : Plane, X ∉ interior T.P.carrier → ¬ GE T.C idx X H) ∧
    (∀ V : Plane, (∃ j k, (T.C.tile j).pts k = V) → V ∉ interior T.P.carrier → (∀ k : Fin M, V ≠ T.P.v k) →
        cntR T.C idx V 0 = 1 ∧ cntR T.C idx V 1 = 1 ∧ cntR T.C idx V 2 = 1) := by
  classical
  haveI : HasFansC T.C.toRegionDissection := hasFansC_poly _ T.P T.region_eq
  have h : CaseIV T.C idx := ⟨idx_dist_of_angle T.C idx hidxA, hidxA, hnc, hγ, fun X => hregc X⟩
  refine ⟨lemma81_i' T.C T.P T.region_eq idx h, fun X H hX => ?_, fun V hv hbd hnv => ?_⟩
  · exact lemma81_ii' T.C T.P T.region_eq idx h (by rw [T.region_eq]; exact hX)
  · exact lemma81_iii' T.C T.P T.region_eq idx h hv (by rw [T.region_eq]; exact hbd) hnv

/-! ## Witness: the 4-tile parallelogram -/

/-- A point at the lowest or highest height of a set lying in a horizontal strip is not interior. -/
theorem not_interior_of_strip {S : Set Plane} {lo hi : ℝ} (hS : ∀ x ∈ S, lo ≤ x 1 ∧ x 1 ≤ hi) {V : Plane} (hV : V 1 = lo ∨ V 1 = hi) :
    V ∉ interior S := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior V h
  have move : ∀ δ : ℝ, |δ| < ε → lo ≤ V 1 + δ ∧ V 1 + δ ≤ hi := by
    intro δ hδ
    have hm : V + EuclideanSpace.single (1 : Fin 2) δ ∈ Metric.ball V ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [PiLp.norm_single] using hδ
    have := hS _ (interior_subset (hb hm))
    simpa using this
  have h2 : |(ε / 2)| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  have h3 : |-(ε / 2)| < ε := by rw [abs_neg]; exact h2
  rcases hV with hV | hV
  · have := (move _ h3).1; linarith
  · have := (move _ h2).2; linarith

/-- The witness tiling as a `PolyTiling`. -/
noncomputable def T4 : PolyTiling (2 + 2) 4 where
  C := Wk77D.F4
  P := Wk77D.PE
  region_eq := Wk77D.F4_region

theorem F4_gamma : angleAt Wk77D.F4.model 2 = Real.pi / 3 := by
  have h := Wk77D.F4_hidxA (Fin.castAdd 2 0) 2
  have hf : Wk77D.fidx (Fin.castAdd 2 0) 2 = 2 := by
    unfold Wk77D.fidx relabelIdx; decide
  change angleAt Wk77D.F4.model (Wk77D.fidx (Fin.castAdd 2 0) 2) = angleAt (Wk77D.F4.tile (Fin.castAdd 2 0)) 2 at h
  rw [hf] at h
  rw [h]
  show cornerAngle ((Wk77D.E4.tile (Fin.castAdd 2 0)).pts 0) ((Wk77D.E4.tile (Fin.castAdd 2 0)).pts 2)
    ((Wk77D.E4.tile (Fin.castAdd 2 0)).pts 1) = Real.pi / 3
  rw [Wk77D.pts0, Wk77D.pts0, Wk77D.pts0]
  show EuclideanGeometry.angle (mkPt wA 0) (mkPt 0 0) (mkPt Wk77D.ss Wk77D.tt) = Real.pi / 3
  have hn : ‖mkPt wA 0 - mkPt 0 0‖ = wA := by
    rw [← dist_eq_norm]
    refine (pow_left_inj₀ dist_nonneg wA_pos.le two_ne_zero).mp ?_
    rw [Wk77D.dsq]; ring
  have hn1 : ‖mkPt Wk77D.ss Wk77D.tt - mkPt 0 0‖ = 1 := by
    rw [← dist_eq_norm]
    refine (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).mp ?_
    rw [Wk77D.dsq]; unfold Wk77D.ss; nlinarith [Wk77D.tt_sq]
  have hin : inner ℝ (mkPt wA 0 - mkPt 0 0) (mkPt Wk77D.ss Wk77D.tt - mkPt 0 0) = wA * Wk77D.ss := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]; ring
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  unfold InnerProductGeometry.angle
  rw [hin, hn, hn1]
  have : wA * Wk77D.ss / (wA * 1) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; unfold Wk77D.ss; have := wA_pos; field_simp
  rw [this, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem F4_y (j : Fin (2 + 2)) (k : Fin 3) : (Wk77D.F4.tile j).pts k 1 = 0 ∨ (Wk77D.F4.tile j).pts k 1 = Wk77D.tt := by
  rw [Wk77D.F4_tile, Wk77D.E4_pts]
  fin_cases j <;> fin_cases k <;> simp [Wk77D.tbl, mkPt]

theorem PE_strip : ∀ x ∈ Wk77D.PE.carrier, (0 : ℝ) ≤ x 1 ∧ x 1 ≤ Wk77D.tt := by
  intro x hx
  have h := (parPoly_carrier (mul_pos two_pos wA_pos) Wk77D.tt_pos x).mp hx
  exact ⟨h.1, h.2.1⟩

theorem F4_vertex_boundary {V : Plane} (hv : ∃ j k, (Wk77D.F4.tile j).pts k = V) : V ∉ interior Wk77D.PE.carrier := by
  obtain ⟨j, k, rfl⟩ := hv
  exact not_interior_of_strip PE_strip (F4_y j k)

theorem F4_mid_not_corner (k : Fin 4) : (mkPt wA 0 : Plane) ≠ Wk77D.PE.v k := by
  have hw := wA_pos
  have h0 : (mkPt wA 0 : Plane) ≠ mkPt 0 0 := Wk77D.mk_ne_x hw.ne'
  have h1 : (mkPt wA 0 : Plane) ≠ mkPt (2 * wA) 0 := Wk77D.mk_ne_x (by intro h; linarith)
  have h2 : ∀ x : ℝ, (mkPt wA 0 : Plane) ≠ mkPt x Wk77D.tt := fun x => Wk77D.mk_ne_y Wk77D.tt_pos.ne
  fin_cases k
  · exact h0
  · exact h1
  · exact h2 _
  · exact h2 _

/-- **Non-vacuity of Lemma 8.1.**  All hypotheses of `lemma81_printed` hold on the 4-tile parallelogram, and clause (iii) applies to a
real boundary vertex `(wA, 0)` that is not a vertex of `A`: it carries one corner of each type. -/
theorem lemma81_witness :
    cntR T4.C Wk77D.fidx (mkPt wA 0) 0 = 1 ∧ cntR T4.C Wk77D.fidx (mkPt wA 0) 1 = 1 ∧ cntR T4.C Wk77D.fidx (mkPt wA 0) 2 = 1 :=
  (lemma81_printed T4 Wk77D.fidx Wk77D.F4_hidxA (fun X => Wk77D.F4_regc X) F4_gamma Wk77D.F4_notComb).2.2 _
    Wk77D.mid_is_interior_vertex.1 (F4_vertex_boundary Wk77D.mid_is_interior_vertex.1) F4_mid_not_corner

/-- **The limit of this witness**: on it `Gamma_a ∪ Gamma_k` is empty, so clauses (i) and (ii) are witnessed only trivially. -/
theorem F4_GE_empty (X H : Plane) : ¬ GE T4.C Wk77D.fidx X H := by
  intro hE
  have hX := (GE_endpoints' T4.C Wk77D.fidx hE).1
  exact (lemma81_printed T4 Wk77D.fidx Wk77D.F4_hidxA (fun X => Wk77D.F4_regc X) F4_gamma Wk77D.F4_notComb).2.1 X H
    (F4_vertex_boundary hX) hE

/-- **Negative control**: "different from the vertices of `A`" cannot be dropped in (iii): at the vertex `(0,0)` of the parallelogram the
conclusion is false (there is no corner of type `alpha`, or not exactly one of each type). -/
theorem lemma81_iii_corner_control :
    (∃ j k, (T4.C.tile j).pts k = mkPt 0 0) ∧ mkPt 0 0 ∉ interior T4.P.carrier ∧
      ¬ (cntR T4.C Wk77D.fidx (mkPt 0 0) 0 = 1 ∧ cntR T4.C Wk77D.fidx (mkPt 0 0) 1 = 1 ∧ cntR T4.C Wk77D.fidx (mkPt 0 0) 2 = 1) := by
  have hv : ∃ j k, (Wk77D.F4.tile j).pts k = mkPt 0 0 :=
    ⟨Fin.castAdd 2 0, 2, by rw [Wk77D.F4_tile, Wk77D.pts0]; rfl⟩
  refine ⟨hv, F4_vertex_boundary hv, ?_⟩
  rintro ⟨h0, h1, h2⟩
  -- three corners of three different types at `(0,0)` would give three different tiles there, but only one tile has `(0,0)` as a vertex
  have one : ∀ (j : Fin (2 + 2)) (k : Fin 3), (Wk77D.F4.tile j).pts k = mkPt 0 0 → j = Fin.castAdd 2 0 ∧ k = 2 := by
    intro j k h
    rw [Wk77D.F4_tile, Wk77D.E4_pts] at h
    have hx := congrArg (fun p : Plane => p 0) h
    have hy := congrArg (fun p : Plane => p 1) h
    have hw := wA_pos
    have hs : (0 : ℝ) < Wk77D.ss := by unfold Wk77D.ss; norm_num
    have ht := Wk77D.tt_pos
    fin_cases j <;> fin_cases k <;> simp [Wk77D.tbl, mkPt] at hx hy <;>
      first | exact ⟨rfl, rfl⟩ | (exfalso; linarith)
  have get : ∀ l : Fin 3, cntR T4.C Wk77D.fidx (mkPt 0 0) l = 1 → Wk77D.fidx (Fin.castAdd 2 0) 2 = l := by
    intro l hl
    unfold cntR at hl
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hl
    have hxm : x ∈ ({x} : Finset _) := Finset.mem_singleton_self x
    rw [← hx] at hxm
    obtain ⟨-, a, b⟩ := Finset.mem_filter.mp hxm
    obtain ⟨e1, e2⟩ := one x.1 x.2 a
    rw [e1, e2] at b
    exact b
  have a := get 0 h0
  have b := get 1 h1
  exact absurd (a.symm.trans b) (by decide)

end Erdos634.Draft.LaczFormal.Wk78

#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma81_printed
#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma81_witness
#print axioms Erdos634.Draft.LaczFormal.Wk78.F4_GE_empty
#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma81_iii_corner_control
