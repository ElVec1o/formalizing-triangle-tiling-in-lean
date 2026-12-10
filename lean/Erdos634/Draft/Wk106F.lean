import Erdos634.Draft.Wk106E

/-!
# Wk106F: in the setting of Laczkovich's Lemma 9.1 the graph `Gamma_a` has no edge

Laczkovich, DCG 48 (2012), Lemma 9.1, states (i) out-degree = in-degree in `Gamma_a`, (ii) no edge starts on the boundary,
(iii) some side of `A` is a multiple of `a`.  `lemma91_Ga_empty` below: under exactly the hypotheses of `Wk78.lemma91_printed`,
`Gamma_a` has no edge.  So clauses (i) and (ii) hold with the empty graph in every instance.  The print neither states nor
implies this.

Proof: every edge lies on a directed cycle (`Wk106A`).  The signed turns of the cycle are `sg_i (e_i alpha + q_i pi/2)`
(`Wk106C.head_turn`).  The `q`-part telescopes to zero.  `sum sg_i e_i = 0` by weighting each tile with the winding number of
the cycle (`Cyc.excess_sum`).  So the total turning is zero.  But the cycle becomes a simple polygon after each edge is moved
slightly to the side of its `a`-run (`Cyc.contact`, `Wk106B.total_turning`), so its total turning is `±2 pi`.

All graph notions and balance properties are Laczkovich's.  Formalization debt only.  NOTE, UNAUDITED.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
  Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal.Graph (V2 crs dt nsq neg2 Par SecOK inInt inCone toV2 TriStep NotComb RunEnd pt_ext)
open Complex Filter Topology

namespace Erdos634.Draft.LaczFormal.Wk106

variable {N n : ℕ} [NeZero n] {D : CongruentRegionDissection N} (C : Cyc D n)

/-! ## the cycle as a polygon in `ℂ` -/

/-- A plane point as a complex number. -/
def pc (Q : Plane) : ℂ := cz (toV2 Q)

theorem pc_eq_toC (Q : Plane) : pc Q = WN.toC Q := by
  unfold WN.toC pc cz toV2
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext <;> simp

theorem pc_inj : Function.Injective pc := by
  intro a b h
  rw [pc_eq_toC, pc_eq_toC] at h
  exact WN.toC.injective h

theorem pc_sub (a b : Plane) : pc (a - b) = pc a - pc b := by
  rw [pc_eq_toC, pc_eq_toC, pc_eq_toC, map_sub]

/-- The vertices of the cycle. -/
def Cyc.p (i : Fin n) : ℂ := pc (C.V i)

theorem pc_mem_segment (a b z : Plane) : z ∈ segment ℝ a b ↔ pc z ∈ segment ℝ (pc a) (pc b) := by
  rw [pc_eq_toC, pc_eq_toC, pc_eq_toC]; exact WN.mem_segment_toC a b z

theorem Cyc.mem_edge {j : Fin n} {z : ℂ} (h : z ∈ segment ℝ (C.p j) (C.p (j + 1))) : ∃ Q ∈ C.seg j, pc Q = z := by
  refine ⟨WN.toC.symm z, ?_, ?_⟩
  · unfold Cyc.seg
    rw [pc_mem_segment, pc_eq_toC (WN.toC.symm z), LinearIsometryEquiv.apply_symm_apply]
    exact h
  · rw [pc_eq_toC, LinearIsometryEquiv.apply_symm_apply]

theorem Cyc.off_edgeSet {Q : Plane} (h : ∀ k, Q ∉ C.seg k) : pc Q ∉ WN.edgeSet C.p := by
  intro hm
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
  obtain ⟨Q', hQ', e⟩ := C.mem_edge hk
  rw [pc_inj e] at hQ'
  exact h k hQ'

/-- The winding number is constant on a convex set which misses the cycle. -/
theorem Cyc.wind_const {S : Set Plane} (hS : Convex ℝ S) (hoff : ∀ y ∈ S, ∀ k, y ∉ C.seg k) {y z : Plane} (hy : y ∈ S)
    (hz : z ∈ S) : WN.wind C.p (pc y) = WN.wind C.p (pc z) := by
  refine WN.wind_const_segment C.p fun w hw => ?_
  have : WN.toC.symm w ∈ segment ℝ y z := by
    rw [pc_mem_segment, pc_eq_toC (WN.toC.symm w), LinearIsometryEquiv.apply_symm_apply]
    exact hw
  have h := C.off_edgeSet (hoff _ (hS.segment_subset hy hz this))
  rwa [pc_eq_toC, LinearIsometryEquiv.apply_symm_apply] at h

/-- Along the edge `k`, differences of points are multiples of its direction. -/
theorem Cyc.seg_diff {k : Fin n} {y z : Plane} (hy : y ∈ C.seg k) (hz : z ∈ C.seg k) :
    ∃ r : ℝ, toV2 (y - z) = (r * (C.E k).d.1, r * (C.E k).d.2) := by
  obtain ⟨T, -, hs⟩ := C.step k
  obtain ⟨s, -, -, e1⟩ := C.mem_seg hy
  obtain ⟨t, -, -, e2⟩ := C.mem_seg hz
  refine ⟨(s - t) * T, ?_⟩
  have e : y - z = (s - t) • (C.V (k + 1) - C.V k) := by rw [e1, e2]; module
  rw [e]
  have a := congrArg Prod.fst hs
  have b := congrArg Prod.snd hs
  simp only [toV2, PiLp.sub_apply] at a b
  unfold toV2
  ext <;> simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  · rw [a]; ring
  · rw [b]; ring

theorem crs_zero_of_par {d d' v : V2} (hd' : d' ≠ 0) (h : crs d d' = 0) {r : ℝ} (hv : v = (r * d'.1, r * d'.2)) :
    crs d v = 0 := by
  rw [hv]; unfold crs at h ⊢; simp only; linear_combination r * h

theorem Cyc.left_end (i : Fin n) : C.V i ∈ C.seg i := left_mem_segment ℝ _ _

theorem Cyc.right_end (i : Fin n) : C.V (i + 1) ∈ C.seg i := right_mem_segment ℝ _ _

/-- A point of an edge which is not a vertex of the cycle is an inner point. -/
theorem Cyc.inner_of_not_vertex {k : Fin n} {P : Plane} (h : P ∈ C.seg k) (hv : ∀ i, P ≠ C.V i) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = C.V k + t • (C.V (k + 1) - C.V k) := by
  obtain ⟨t, t0, t1, e⟩ := C.mem_seg h
  refine ⟨t, lt_of_le_of_ne t0 ?_, lt_of_le_of_ne t1 ?_, e⟩
  · intro h0
    apply hv k
    rw [e, ← h0, zero_smul, add_zero]
  · intro h1
    apply hv (k + 1)
    rw [e, h1, one_smul, add_sub_cancel]

/-! ## B3: the shifted cycle is simple -/

theorem cr_U {a b : V2} : cr (U a) (U b) = crs a b * (‖cz a‖⁻¹ * ‖cz b‖⁻¹) := by
  unfold U
  simp only [cr, div_ofReal_re, div_ofReal_im, cz, crs]
  ring

theorem cr_U_zero {a b : V2} (h : crs a b = 0) (c : ℝ) : cr (U a) ((c : ℂ) * cz b) = 0 := by
  have e : cr (U a) ((c : ℂ) * cz b) = c * (‖cz a‖⁻¹ * crs a b) := by
    unfold U
    simp only [cr, div_ofReal_re, div_ofReal_im, mul_re, mul_im, ofReal_re, ofReal_im, cz, crs]
    ring
  rw [e, h]; ring

theorem pc_of_toV2 {v d : V2} {r : ℝ} {Q : Plane} (h : toV2 Q = (r * d.1, r * d.2)) : pc Q = (r : ℂ) * cz d := by
  unfold pc
  rw [h]
  apply Complex.ext <;> simp [cz]

/-- The polygon data of the cycle. -/
theorem Cyc.poly : Poly C.p (fun i => U (C.E i).d) (fun i => (C.E i).sg) (fun i => ‖C.p (i + 1) - C.p i‖) where
  three := C.three
  inj := fun a b h => C.inj (pc_inj h)
  unit := fun k => by
    rw [normSq_eq_norm_sq, norm_U (C.E k).hd, one_pow]
  sgn := fun k => by
    unfold EdgeD.sg
    cases (C.E k).left <;> simp
  Lpos := fun k => by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have h' : C.V (k + 1) = C.V k := pc_inj h
    obtain ⟨T, hT, hs⟩ := C.step k
    have a := congrArg Prod.fst hs
    have b := congrArg Prod.snd hs
    simp only [toV2, PiLp.sub_apply, h', sub_self] at a b
    exact (C.E k).hd (Prod.ext ((mul_eq_zero.mp a.symm).resolve_left hT.ne') ((mul_eq_zero.mp b.symm).resolve_left hT.ne'))
  step := fun k => by
    obtain ⟨T, hT, hs⟩ := C.step k
    have e : C.p (k + 1) - C.p k = (T : ℂ) * cz (C.E k).d := by
      unfold Cyc.p
      rw [← pc_sub]; exact pc_of_toV2 (v := (C.E k).d) hs
    have e2 : C.p (k + 1) - C.p k = ((‖C.p (k + 1) - C.p k‖ : ℝ) : ℂ) * U (C.E k).d := by
      have en : ‖C.p (k + 1) - C.p k‖ = T * ‖cz (C.E k).d‖ := by
        rw [e, norm_mul, norm_real, Real.norm_of_nonneg hT.le]
      rw [en, ofReal_mul, mul_assoc, ← cz_eq_U (C.E k).hd]
      exact e
    rw [real_smul, ← e2]; ring
  turn := fun k => by
    rw [cr_U]
    have h := C.turn k
    have p1 : 0 < ‖cz (C.E k).d‖ := norm_pos_iff.2 (cz_ne (C.E k).hd)
    have p2 : 0 < ‖cz (C.E (k + 1)).d‖ := norm_pos_iff.2 (cz_ne (C.E (k + 1)).hd)
    have : (C.E k).sg * (crs (C.E k).d (C.E (k + 1)).d * (‖cz (C.E k).d‖⁻¹ * ‖cz (C.E (k + 1)).d‖⁻¹)) =
        ((C.E k).sg * crs (C.E k).d (C.E (k + 1)).d) * (‖cz (C.E k).d‖⁻¹ * ‖cz (C.E (k + 1)).d‖⁻¹) := by ring
    rw [this]
    positivity

/-- The two facts about antiparallel meeting edges needed by the separation lemmas. -/
theorem Cyc.opposite_data {j k : Fin n} (hpar : crs (C.E j).d (C.E k).d = 0)
    (hm : (∃ c : ℝ, 0 < c ∧ (C.E k).d = (-(c * (C.E j).d.1), -(c * (C.E j).d.2))) ∧ (C.E k).left = (C.E j).left)
    {Q : Plane} (hQj : Q ∈ C.seg j) (hQk : Q ∈ C.seg k) :
    U (C.E k).d = (-1 : ℝ) • U (C.E j).d ∧ cr (U (C.E j).d) (C.p k - C.p j) = 0 ∧
      (-1 : ℝ) * (C.E k).sg = -(C.E j).sg := by
  obtain ⟨⟨c, hc, hd⟩, hl⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · have e : (C.E k).d = neg2 (c * (C.E j).d.1, c * (C.E j).d.2) := by rw [hd]; rfl
    rw [e, U_neg, U_smul (u := (c * (C.E j).d.1, c * (C.E j).d.2)) hc rfl, neg_one_smul]
  · obtain ⟨r1, h1⟩ := C.seg_diff hQj (C.left_end j)
    obtain ⟨r2, h2⟩ := C.seg_diff hQk (C.left_end k)
    have e : C.p k - C.p j = pc (Q - C.V j) - pc (Q - C.V k) := by
      unfold Cyc.p; rw [pc_sub, pc_sub]; ring
    have e2 : C.p k - C.p j = ((r1 + r2 * c : ℝ) : ℂ) * cz (C.E j).d := by
      rw [e, pc_of_toV2 (v := (C.E j).d) h1, pc_of_toV2 (v := (C.E j).d) h2]
      have : cz (C.E k).d = -((c : ℂ) * cz (C.E j).d) := by
        rw [hd]; apply Complex.ext <;> simp [cz]
      rw [this]; push_cast; ring
    rw [e2]
    exact cr_U_zero (by unfold crs; ring) _
  · unfold EdgeD.sg
    rw [hl]
    ring

section

variable {idx : Fin N → Equiv.Perm (Fin 3)}
  (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
  (hnc : NotComb (slen D 0) (slen D 1) (slen D 2))
include hidx hnc

/-- The T-contact: the edge `j` starts at an inner point of the edge `k`, across it. -/
theorem Cyc.contact_T (j k : Fin n) (hjk : j ≠ k) (h2 : j ≠ k + 1) (hnp : crs (C.E j).d (C.E k).d ≠ 0)
    {Q : Plane} (hQj : Q = C.V j ∨ Q = C.V (j + 1)) {t : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (hQk : Q = C.V k + t • (C.V (k + 1) - C.V k)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Disjoint
        (segment ℝ (wc C.p (fun i => U (C.E i).d) (fun i => (C.E i).sg) ε j)
          (wc C.p (fun i => U (C.E i).d) (fun i => (C.E i).sg) ε (j + 1)))
        (segment ℝ (wc C.p (fun i => U (C.E i).d) (fun i => (C.E i).sg) ε k)
          (wc C.p (fun i => U (C.E i).d) (fun i => (C.E i).sg) ε (k + 1))) := by
  rcases hQj with hQ | hQ
  swap
  · exact absurd (C.par_at_head hidx hnc j k t0 t1 (hQ ▸ hQk)) hnp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, (sub_add_cancel j 1).symm⟩
  have hik : i ≠ k := fun h => h2 (by rw [h])
  have hpar : crs (C.E i).d (C.E k).d = 0 := C.par_at_head hidx hnc i k t0 t1 (hQ ▸ hQk)
  have m1 : Q ∈ C.seg i := hQ ▸ C.right_end i
  have m2 : Q ∈ C.seg k := by
    unfold Cyc.seg; rw [segment_eq_image']; exact ⟨t, ⟨t0.le, t1.le⟩, hQk.symm⟩
  have hm := C.parallel_meet hidx hnc i k hik hpar m1 m2
  obtain ⟨a, b, c⟩ := C.opposite_data hpar hm m1 m2
  filter_upwards [Lc_pos C.poly (i + 1), self_mem_nhdsWithin] with ε hL hε
  exact sep_T C.poly (i := i) (k := k) (τ := -1) (Or.inr rfl) a b c hε hL

/-- **The contact condition of B3 holds.** -/
theorem Cyc.contact (j k : Fin n) (hjk : j ≠ k) (h1 : k ≠ j + 1) (h2 : j ≠ k + 1)
    (hmeet : ¬ Disjoint (segment ℝ (C.p j) (C.p (j + 1))) (segment ℝ (C.p k) (C.p (k + 1)))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Disjoint
        (segment ℝ (wc C.p (fun i => U (C.E i).d) (fun i => (C.E i).sg) ε j)
          (wc C.p (fun i => U (C.E i).d) (fun i => (C.E i).sg) ε (j + 1)))
        (segment ℝ (wc C.p (fun i => U (C.E i).d) (fun i => (C.E i).sg) ε k)
          (wc C.p (fun i => U (C.E i).d) (fun i => (C.E i).sg) ε (k + 1))) := by
  obtain ⟨z, z1, z2⟩ := Set.not_disjoint_iff.mp hmeet
  obtain ⟨Q, hQj, e1⟩ := C.mem_edge z1
  obtain ⟨Q', hQk, e2⟩ := C.mem_edge z2
  have : Q' = Q := pc_inj (e2.trans e1.symm)
  rw [this] at hQk
  by_cases hpar : crs (C.E j).d (C.E k).d = 0
  · have hm := C.parallel_meet hidx hnc j k hjk hpar hQj hQk
    obtain ⟨a, b, c⟩ := C.opposite_data hpar hm hQj hQk
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact sep_opposite C.poly (j := j) (k := k) (τ := -1) (Or.inr rfl) a b c hε
  have hpar' : crs (C.E k).d (C.E j).d ≠ 0 := by
    intro h; apply hpar
    unfold crs at h ⊢; linear_combination (-1 : ℝ) * h
  obtain ⟨s, s0, s1, es⟩ := C.mem_seg hQj
  obtain ⟨t, t0, t1, et⟩ := C.mem_seg hQk
  have ends : ∀ (i : Fin n) (r : ℝ), 0 ≤ r → r ≤ 1 → Q = C.V i + r • (C.V (i + 1) - C.V i) →
      (0 < r ∧ r < 1) ∨ (Q = C.V i ∨ Q = C.V (i + 1)) := by
    intro i r r0 r1 e
    rcases eq_or_lt_of_le r0 with h | h
    · right; left; rw [e, ← h, zero_smul, add_zero]
    rcases eq_or_lt_of_le r1 with h' | h'
    · right; right; rw [e, h', one_smul, add_sub_cancel]
    exact Or.inl ⟨h, h'⟩
  rcases ends j s s0 s1 es with ⟨a, b⟩ | hj <;> rcases ends k t t0 t1 et with ⟨c, d⟩ | hk
  · exact absurd (C.par_inner hidx hnc j k a b c d (es.symm.trans et)) hpar
  · have := C.contact_T hidx hnc k j hjk.symm h1 hpar' hk a b es
    filter_upwards [this] with ε h
    exact h.symm
  · exact C.contact_T hidx hnc j k hjk h2 hpar hj c d et
  · exfalso
    rcases hj with hj | hj <;> rcases hk with hk | hk
    · exact hjk (C.inj (hj.symm.trans hk))
    · exact h2 (C.inj (hj.symm.trans hk))
    · exact h1 (C.inj (hj.symm.trans hk)).symm
    · exact hjk (add_right_cancel (C.inj (hj.symm.trans hk)))

/-- **B3 applied to the cycle**: the turning angles add up to `±2 pi`. -/
theorem Cyc.total_turning :
    ∑ k : Fin n, arg (U (C.E k).d / U (C.E (k - 1)).d) = 2 * Real.pi ∨
      ∑ k : Fin n, arg (U (C.E k).d / U (C.E (k - 1)).d) = -(2 * Real.pi) :=
  Wk106.total_turning C.poly (C.contact hidx hnc)

end

/-! ## B2: the winding count -/

theorem tile_interior_nonempty (T : Tri) : (interior T.carrier).Nonempty := by
  have hcar : T.carrier = convexHull ℝ (Set.range T.basis) := rfl
  rw [hcar, interior_convexHull_nonempty_iff_affineSpan_eq_top]
  exact T.basis.tot

/-- A point interior to the tile `t`. -/
noncomputable def cen (D : CongruentRegionDissection N) (t : Fin N) : Plane :=
  (tile_interior_nonempty (D.tile t)).choose

theorem cen_mem (D : CongruentRegionDissection N) (t : Fin N) : cen D t ∈ interior (D.tile t).carrier :=
  (tile_interior_nonempty (D.tile t)).choose_spec

/-- The winding number of the cycle about the tile `t`. -/
noncomputable def Cyc.wn (t : Fin N) : ℝ := WN.wind C.p (pc (cen D t))

theorem Cyc.seg_not_interior (k : Fin n) {y : Plane} (hy : y ∈ C.seg k) (t : Fin N) : y ∉ interior (D.tile t).carrier :=
  edge_not_interior (C.E k) hy t

/-- A convex set which misses the cycle and meets the interior of the tile `t` sees the winding number of that tile. -/
theorem Cyc.wn_eq {S : Set Plane} (hS : Convex ℝ S) (hoff : ∀ y ∈ S, ∀ k, y ∉ C.seg k) {t : Fin N} {y z : Plane}
    (hy : y ∈ S) (hyt : y ∈ interior (D.tile t).carrier) (hz : z ∈ S) : C.wn t = WN.wind C.p (pc z) := by
  have hconv : Convex ℝ (interior (D.tile t).carrier) :=
    (show Convex ℝ (D.tile t).carrier from convex_convexHull ℝ _).interior
  have h1 : C.wn t = WN.wind C.p (pc y) :=
    C.wind_const hconv (fun w hw k hk => C.seg_not_interior k hk t hw) (cen_mem D t) hyt
  rw [h1]
  exact C.wind_const hS hoff hy hz

/-- Close to any point, an edge which comes near it passes through it. -/
theorem Cyc.near (P : Plane) : ∀ᶠ y in 𝓝 P, ∀ k, y ∈ C.seg k → P ∈ C.seg k := by
  refine eventually_all.2 fun k => ?_
  by_cases h : P ∈ C.seg k
  · exact Eventually.of_forall fun _ _ => h
  have hc : IsClosed (C.seg k) := by
    unfold Cyc.seg
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds h] with y hy h'
  exact absurd h' hy

theorem Cyc.near_ball (P : Plane) : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball P r, ∀ k, y ∈ C.seg k → P ∈ C.seg k := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (C.near P)
  exact ⟨r, hr, h⟩

/-- The open half plane `0 < c * crs d (y - P)`. -/
theorem convex_half (c : ℝ) (d : V2) (P : Plane) : Convex ℝ {y : Plane | 0 < c * crs d (toV2 (y - P))} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  have e : c * crs d (toV2 (a • x + b • y - P)) = a * (c * crs d (toV2 (x - P))) + b * (c * crs d (toV2 (y - P))) := by
    obtain rfl : b = 1 - a := by linarith
    unfold crs toV2
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  rcases eq_or_lt_of_le ha with h | h
  · have : b = 1 := by linarith
    rw [← h, this]; simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

theorem toV2_smul_sub (P w : Plane) (s : ℝ) : toV2 (P + s • w - P) = (s * (toV2 w).1, s * (toV2 w).2) := by
  rw [add_sub_cancel_left]; unfold toV2; simp

theorem crs_smul_right (d w : V2) (s : ℝ) : crs d (s * w.1, s * w.2) = s * crs d w := by unfold crs; ring

theorem crs_swap (a b : V2) : crs a b = -crs b a := by unfold crs; ring

/-- The inner point of a side is not a vertex of its tile. -/
theorem side_not_vertex {i : Fin N} {d : V2} {b : Bool} {A B : Plane} (hS : Side D i d b A B) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ < 1) (l : Fin 3) : (D.tile i).pts l ≠ A + σ • (B - A) := by
  intro h
  obtain ⟨kk, f, g, hfk, hgk, hgf, -, hco⟩ := side_coords hS
  have c : ∀ j m : Fin 3, (D.tile i).basis.coord j ((D.tile i).pts m) = if j = m then 1 else 0 := by
    intro j m
    have hb : (D.tile i).pts m = (D.tile i).basis m := rfl
    rw [hb, AffineBasis.coord_apply]
  have hk := (hco σ).2.1
  rw [← h, c] at hk
  split_ifs at hk <;> linarith

/-- The tiles with a vertex at an inner point of a side of the tile `s` reach into the other half plane. -/
theorem other_side {s t : Fin N} {d : V2} {b : Bool} {A B P : Plane} (hd : d ≠ 0) (hS : Side D s d b A B) {σ : ℝ}
    (h0 : 0 < σ) (h1 : σ < 1) (hP : P = A + σ • (B - A)) {k : Fin 3} (hk : (D.tile t).pts k = P) :
    ∃ w : Plane, 0 < -sb b * crs d (toV2 w) ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → P + r • w ∈ interior (D.tile t).carrier := by
  set w : Plane := cen D t - P with hw
  have hPt : P ∈ (D.tile t).carrier := by rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  have hconv : Convex ℝ (D.tile t).carrier := convex_convexHull ℝ _
  have seg : ∀ c : Plane, c ∈ interior (D.tile t).carrier → ∀ r : ℝ, 0 < r → r ≤ 1 →
      P + r • (c - P) ∈ interior (D.tile t).carrier := fun c hc r r0 r1 =>
    hconv.add_smul_sub_mem_interior hPt hc ⟨r0, r1⟩
  refine ⟨w, ?_, fun r r0 r1 => seg _ (cen_mem D t) r r0 r1⟩
  by_contra hcon
  push Not at hcon
  have hge : 0 ≤ sb b * crs d (toV2 w) := by linarith
  set ν : Plane := sb b • (!₂[-d.2, d.1] : Plane) with hν
  have hνpos : 0 < sb b * crs d (toV2 ν) := by
    have : crs d (toV2 ν) = sb b * (d.1 ^ 2 + d.2 ^ 2) := by
      rw [hν]; unfold crs toV2; simp; ring
    rw [this]
    have hs : sb b * sb b = 1 := by cases b <;> simp [sb]
    rw [← mul_assoc, hs, one_mul]
    have : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hd (Prod.ext hh.1 hh.2)
    rcases this with h | h <;> positivity
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cen D t + ε • ν ∈ interior (D.tile t).carrier := by
    have hc : Continuous fun ε : ℝ => cen D t + ε • ν := by fun_prop
    have : Tendsto (fun ε : ℝ => cen D t + ε • ν) (𝓝 0) (𝓝 (cen D t)) := by
      have := hc.tendsto 0
      simpa using this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (isOpen_interior.mem_nhds (cen_mem D t))
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0' : (0 : ℝ) < ε := hε0
  set w' : Plane := cen D t + ε • ν - P with hw'
  have hpos : 0 < sb b * crs d (toV2 w') := by
    have e : sb b * crs d (toV2 w') = sb b * crs d (toV2 w) + ε * (sb b * crs d (toV2 ν)) := by
      rw [hw', hw]
      unfold crs toV2
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact add_pos_of_nonneg_of_pos hge (mul_pos hε0' hνpos)
  have a := side_half_disk hS h0 h1 hpos
  rw [← hP] at a
  have b1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 :=
    (eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨r1, r2⟩, r0⟩ := ((a.and b1).and self_mem_nhdsWithin).exists
  have r3 := seg _ hε r r0 r2
  have hst : s = t := by
    by_contra hne
    exact Set.disjoint_left.mp (D.interiors_disjoint hne) r1 r3
  subst hst
  exact side_not_vertex hS h0 h1 k (hk.trans hP)

/-- The winding-weighted `alpha - beta` excess at a point. -/
noncomputable def Cyc.g (idx : Fin N → Equiv.Perm (Fin 3)) (P : Plane) : ℝ := ∑ t, C.wn t * (chiAt D idx P t : ℝ)

theorem Cyc.g_total (idx : Fin N → Equiv.Perm (Fin 3)) : ∑ P ∈ RG.vtxSet D.toRegionDissection, C.g idx P = 0 := by
  unfold Cyc.g
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [← Finset.mul_sum]
  have : ∑ P ∈ RG.vtxSet D.toRegionDissection, (chiAt D idx P t : ℝ) = ∑ k : Fin 3, ((chi (idx t k) : ℤ) : ℝ) := by
    unfold chiAt
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmem : (D.tile t).pts k ∈ RG.vtxSet D.toRegionDissection := RG.mem_vtxSet.mpr ⟨t, k, rfl⟩
    rw [Finset.sum_ite_eq, if_pos hmem]
  rw [this]
  have : ∑ k : Fin 3, ((chi (idx t k) : ℤ) : ℝ) = 0 := by
    rw [Equiv.sum_comp (idx t) (fun l => ((chi l : ℤ) : ℝ)), Fin.sum_univ_three]
    simp [chi]
  rw [this, mul_zero]

theorem Cyc.g_const {idx : Fin N → Equiv.Perm (Fin 3)} (hregc : ∀ X, RG.cnt D idx X 0 = RG.cnt D idx X 1) {P : Plane} {a : ℝ}
    (h : ∀ t, (∃ k, (D.tile t).pts k = P) → C.wn t = a) : C.g idx P = 0 := by
  have e : C.g idx P = a * ∑ t, (chiAt D idx P t : ℝ) := by
    unfold Cyc.g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : ∃ k, (D.tile t).pts k = P
    · rw [h t ht]
    · rw [chiAt_nonvertex D idx (fun k hk => ht ⟨k, hk⟩)]; simp
  have z : ∑ t, (chiAt D idx P t : ℝ) = 0 := by
    exact_mod_cast sum_chiAt D idx hregc P
  rw [e, z, mul_zero]

section

variable {idx : Fin N → Equiv.Perm (Fin 3)}
  (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
  (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) (hregc : ∀ X, RG.cnt D idx X 0 = RG.cnt D idx X 1)
include hidx hnc hregc

/-- Away from the vertices of the cycle the weighted excess vanishes. -/
theorem Cyc.g_off {P : Plane} (hP : P ∈ RG.vtxSet D.toRegionDissection) (hv : ∀ i, P ≠ C.V i) : C.g idx P = 0 := by
  obtain ⟨t0, k0, h0⟩ := RG.mem_vtxSet.mp hP
  obtain ⟨r, hr, hnear⟩ := C.near_ball P
  by_cases hon : ∃ m, P ∈ C.seg m
  swap
  · -- `P` off the cycle
    refine C.g_const hregc (a := WN.wind C.p (pc P)) fun t ⟨k, hk⟩ => ?_
    have hoff : ∀ y ∈ Metric.ball P r, ∀ m, y ∉ C.seg m := fun y hy m h => hon ⟨m, hnear y hy m h⟩
    have hPt : P ∈ closure (interior (D.tile t).carrier) := by
      have hconv : Convex ℝ (D.tile t).carrier := convex_convexHull ℝ _
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior (tile_interior_nonempty _)]
      exact subset_closure (by rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩)
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.mp hPt _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    exact C.wn_eq (convex_ball P r) hoff y1 y2 (Metric.mem_ball_self hr)
  · obtain ⟨m, hm⟩ := hon
    obtain ⟨τ, τ0, τ1, eτ⟩ := C.inner_of_not_vertex hm hv
    obtain ⟨s, b, A, B, σ, hS, σ0, σ1, hQ⟩ := edge_inner hidx hnc (C.E m) τ0 τ1.le
    have hPs : P = A + σ • (B - A) := eτ.trans hQ
    set S : Set Plane := {y | 0 < -sb b * crs (C.E m).d (toV2 (y - P))} ∩ Metric.ball P r with hSdef
    have hSc : Convex ℝ S := (convex_half _ _ _).inter (convex_ball P r)
    have hoff : ∀ y ∈ S, ∀ k, y ∉ C.seg k := by
      intro y hy k hk
      have hPk := hnear y hy.2 k hk
      obtain ⟨t, t0, t1, et⟩ := C.inner_of_not_vertex hPk hv
      have hpar := C.par_inner hidx hnc m k τ0 τ1 t0 t1 (eτ.symm.trans et)
      obtain ⟨c, hc⟩ := C.seg_diff hk hPk
      have := crs_zero_of_par (C.E k).hd hpar hc
      have h := hy.1
      simp only [Set.mem_setOf_eq, this, mul_zero, lt_self_iff_false] at h
    have into : ∀ t, (∃ k, (D.tile t).pts k = P) → ∃ y ∈ S, y ∈ interior (D.tile t).carrier := by
      intro t ⟨k, hk⟩
      obtain ⟨w, hw, hint⟩ := other_side (C.E m).hd hS σ0 σ1 hPs hk
      have ev1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P + ρ • w ∈ Metric.ball P r := by
        have hc : Continuous fun ρ : ℝ => P + ρ • w := by fun_prop
        have : Tendsto (fun ρ : ℝ => P + ρ • w) (𝓝 0) (𝓝 P) := by
          have := hc.tendsto 0
          simpa using this
        exact (this.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds P hr)
      have ev2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 := (eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds
      obtain ⟨ρ, ⟨a1, a2⟩, a0⟩ := ((ev1.and ev2).and self_mem_nhdsWithin).exists
      have a0' : (0 : ℝ) < ρ := a0
      refine ⟨P + ρ • w, ⟨?_, a1⟩, hint ρ a0' a2⟩
      show 0 < -sb b * crs (C.E m).d (toV2 (P + ρ • w - P))
      rw [toV2_smul_sub, crs_smul_right]
      have : -sb b * (ρ * crs (C.E m).d (toV2 w)) = ρ * (-sb b * crs (C.E m).d (toV2 w)) := by ring
      rw [this]; exact mul_pos a0' hw
    obtain ⟨y0, hy0, -⟩ := into t0 ⟨k0, h0⟩
    refine C.g_const hregc (a := WN.wind C.p (pc y0)) fun t ht => ?_
    obtain ⟨y, hy, hyt⟩ := into t ht
    exact C.wn_eq hSc hoff hy hyt hy0

/-- At the vertex `V (i+1)` the weighted excess is `-sg_i` times the excess of the set `A` of `head_turn`. -/
theorem Cyc.g_on (i : Fin n) (A : Finset (Fin N))
    (hA : ∀ t ∈ A, InCones D (C.V (i + 1)) t fun w => 0 < (C.E i).sg * crs (C.E i).d w ∧
      0 < (C.E i).sg * crs w (C.E (i + 1)).d)
    (hB : ∀ t ∉ A, (∃ k, (D.tile t).pts k = C.V (i + 1)) → InCones D (C.V (i + 1)) t
      fun w => 0 < (C.E i).sg * crs (C.E (i + 1)).d w ∧ 0 < (C.E i).sg * crs (C.E i).d w) :
    C.g idx (C.V (i + 1)) = -((C.E i).sg * ((∑ t ∈ A, chiAt D idx (C.V (i + 1)) t : ℤ) : ℝ)) := by
  set P := C.V (i + 1) with hP
  set d := (C.E i).d with hd
  set d' := (C.E (i + 1)).d with hd'
  set σ := (C.E i).sg with hσ
  have hσ1 : σ = 1 ∨ σ = -1 := C.poly.sgn i
  have hσσ : σ * σ = 1 := by rcases hσ1 with h | h <;> rw [h] <;> norm_num
  have hturn : 0 < σ * crs d d' := C.turn i
  obtain ⟨r, hr, hnear⟩ := C.near_ball P
  set SA : Set Plane := ({y | 0 < σ * crs d (toV2 (y - P))} ∩ {y | 0 < (-σ) * crs d' (toV2 (y - P))}) ∩ Metric.ball P r
    with hSA
  set SB : Set Plane := ({y | 0 < σ * crs d' (toV2 (y - P))} ∩ {y | 0 < σ * crs d (toV2 (y - P))}) ∩ Metric.ball P r
    with hSB
  have cA : Convex ℝ SA := ((convex_half _ _ _).inter (convex_half _ _ _)).inter (convex_ball P r)
  have cB : Convex ℝ SB := ((convex_half _ _ _).inter (convex_half _ _ _)).inter (convex_ball P r)
  have flipA : ∀ w : V2, σ * crs w d' = (-σ) * crs d' w := fun w => by rw [crs_swap w d']; ring
  -- both cones miss the cycle
  have miss : ∀ y ∈ Metric.ball P r, ∀ k, y ∈ C.seg k → crs d (toV2 (y - P)) = 0 ∨ crs d' (toV2 (y - P)) = 0 := by
    intro y hy k hk
    have hPk := hnear y hy k hk
    by_cases hv : ∃ j, P = C.V j
    · obtain ⟨j, hj⟩ := hv
      have hji : j = i + 1 := (C.inj (hP.symm.trans hj)).symm
      obtain ⟨τ, τ0, τ1, eτ⟩ := C.mem_seg hPk
      rcases eq_or_lt_of_le τ0 with h | h
      · have : P = C.V k := by rw [eτ, ← h, zero_smul, add_zero]
        have hk1 : k = i + 1 := (C.inj (hP.symm.trans this)).symm
        subst hk1
        obtain ⟨c, hc⟩ := C.seg_diff hk hPk
        right
        exact crs_zero_of_par (C.E (i + 1)).hd (by unfold crs; ring) hc
      rcases eq_or_lt_of_le τ1 with h' | h'
      · have : P = C.V (k + 1) := by rw [eτ, h', one_smul, add_sub_cancel]
        have hk1 : k = i := (add_right_cancel (C.inj (hP.symm.trans this))).symm
        subst hk1
        obtain ⟨c, hc⟩ := C.seg_diff hk hPk
        left
        exact crs_zero_of_par (C.E k).hd (by unfold crs; ring) hc
      have hpar := C.par_at_head hidx hnc i k h h' eτ
      obtain ⟨c, hc⟩ := C.seg_diff hk hPk
      left
      exact crs_zero_of_par (C.E k).hd hpar hc
    · push Not at hv
      exact absurd rfl (hv (i + 1))
  have offA : ∀ y ∈ SA, ∀ k, y ∉ C.seg k := by
    intro y hy k hk
    obtain ⟨⟨h1, h2⟩, h3⟩ := hy
    simp only [Set.mem_setOf_eq] at h1 h2
    rcases miss y h3 k hk with h | h
    · rw [h, mul_zero] at h1; exact lt_irrefl _ h1
    · rw [h, mul_zero] at h2; exact lt_irrefl _ h2
  have offB : ∀ y ∈ SB, ∀ k, y ∉ C.seg k := by
    intro y hy k hk
    obtain ⟨⟨h1, h2⟩, h3⟩ := hy
    simp only [Set.mem_setOf_eq] at h1 h2
    rcases miss y h3 k hk with h | h
    · rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    · rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  -- the jump of the winding number across the edge `i + 1`
  have jump : ∃ yA ∈ SA, ∃ yB ∈ SB, WN.wind C.p (pc yB) = WN.wind C.p (pc yA) + σ := by
    obtain ⟨T', hT', hs0'⟩ := C.step (i + 1)
    have hs' : toV2 (C.V (i + 1 + 1) - P) = (T' * d'.1, T' * d'.2) := hs0'
    set v : Plane := C.V (i + 1 + 1) - P with hv
    set rv : Plane := !₂[-(v 1), v 0] with hrv
    have a1 := congrArg Prod.fst hs'
    have a2 := congrArg Prod.snd hs'
    simp only [toV2] at a1 a2
    have hd'0 : d' ≠ 0 := (C.E (i + 1)).hd
    have hsq : 0 < d'.1 ^ 2 + d'.2 ^ 2 := by
      have : d'.1 ≠ 0 ∨ d'.2 ≠ 0 := by
        by_contra hh
        push Not at hh
        exact hd'0 (Prod.ext hh.1 hh.2)
      rcases this with h | h <;> positivity
    have pt : ∀ s u : ℝ, crs d' (toV2 (P + s • v + u • rv - P)) = u * (T' * (d'.1 ^ 2 + d'.2 ^ 2)) ∧
        crs d (toV2 (P + s • v + u • rv - P)) = s * (T' * crs d d') + u * crs d (toV2 rv) := by
      intro s u
      have e : P + s • v + u • rv - P = s • v + u • rv := by abel
      rw [e]
      have r0 : rv 0 = -(v 1) := by simp [hrv]
      have r1 : rv 1 = v 0 := by simp [hrv]
      constructor
      · unfold crs toV2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, r0, r1]
        rw [a1, a2]; ring
      · unfold crs toV2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, r0, r1]
        rw [a1, a2]; ring
    have ev0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), P + s • v ∈ Metric.ball P r ∧ s < 1 := by
      have hc : Continuous fun s : ℝ => P + s • v := by fun_prop
      have : Tendsto (fun s : ℝ => P + s • v) (𝓝 0) (𝓝 P) := by
        have := hc.tendsto 0
        simpa using this
      exact ((this.eventually (Metric.ball_mem_nhds P hr)).and (eventually_lt_nhds one_pos)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s0, ⟨hs0b, hs01⟩, hs00⟩ := (ev0.and self_mem_nhdsWithin).exists
    have hs00' : (0 : ℝ) < s0 := hs00
    have hside : ∀ u : ℝ, WN.sidePt (C.p (i + 1)) (C.p (i + 1 + 1)) s0 u = pc (P + s0 • v + u • rv) := by
      intro u
      unfold WN.sidePt Cyc.p
      rw [← hP]
      have e1 : pc (C.V (i + 1 + 1)) - pc P = pc v := by rw [hv, pc_sub]
      have e2 : pc (P + s0 • v + u • rv) = pc P + (s0 : ℂ) * pc v + (u : ℂ) * (I * pc v) := by
        have r0 : rv 0 = -(v 1) := by simp [hrv]
        have r1 : rv 1 = v 0 := by simp [hrv]
        apply Complex.ext <;> simp [pc, cz, toV2, r0, r1]
      rw [e1, e2]; ring
    have hdne : C.p (i + 1 + 1) - C.p (i + 1) ≠ 0 := by
      rw [← norm_pos_iff]; exact C.poly.Lpos (i + 1)
    have hother : ∀ j, j ≠ i + 1 → WN.sidePt (C.p (i + 1)) (C.p (i + 1 + 1)) s0 0 ∉ segment ℝ (C.p j) (C.p (j + 1)) := by
      intro j hj hmem
      rw [hside 0] at hmem
      obtain ⟨Q, hQ, e⟩ := C.mem_edge hmem
      have hQe : Q = P + s0 • v := by
        have := pc_inj e
        rw [zero_smul, add_zero] at this
        exact this
      rw [hQe] at hQ
      have hcr : crs d (toV2 (P + s0 • v - P)) ≠ 0 := by
        have := (pt s0 0).2
        rw [zero_smul, add_zero, zero_mul, add_zero] at this
        rw [this]
        have : crs d d' ≠ 0 := by
          intro h; rw [h, mul_zero] at hturn; exact lt_irrefl _ hturn
        exact mul_ne_zero hs00'.ne' (mul_ne_zero hT'.ne' this)
      rcases miss _ hs0b j hQ with h | h
      · exact hcr h
      -- the point is on the line of the new edge only
      have hPj := hnear _ hs0b j hQ
      obtain ⟨c, hc⟩ := C.seg_diff hQ hPj
      obtain ⟨τ, τ0, τ1, eτ⟩ := C.mem_seg hPj
      rcases eq_or_lt_of_le τ0 with h0 | h0
      · have : P = C.V j := by rw [eτ, ← h0, zero_smul, add_zero]
        exact hj (C.inj (hP.symm.trans this)).symm
      rcases eq_or_lt_of_le τ1 with h1 | h1
      · have : P = C.V (j + 1) := by rw [eτ, h1, one_smul, add_sub_cancel]
        have hji : j = i := (add_right_cancel (C.inj (hP.symm.trans this))).symm
        subst hji
        exact hcr (crs_zero_of_par (C.E j).hd (by unfold crs; ring) hc)
      have hpar := C.par_at_head hidx hnc i j h0 h1 eτ
      exact hcr (crs_zero_of_par (C.E j).hd hpar hc)
    have hj := WN.wind_jump C.p (i + 1) hdne hs00' hs01 hother
    have evb : ∀ u0 : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), P + s0 • v + (u0 * u) • rv ∈ Metric.ball P r ∧
        0 < σ * crs d (toV2 (P + s0 • v + (u0 * u) • rv - P)) := by
      intro u0
      have hc : Continuous fun u : ℝ => P + s0 • v + (u0 * u) • rv := by fun_prop
      have t1 : Tendsto (fun u : ℝ => P + s0 • v + (u0 * u) • rv) (𝓝 0) (𝓝 (P + s0 • v)) := by
        have := hc.tendsto 0
        simpa using this
      have c2 : Continuous fun u : ℝ => σ * (s0 * (T' * crs d d') + (u0 * u) * crs d (toV2 rv)) := by fun_prop
      have t2 : Tendsto (fun u : ℝ => σ * (s0 * (T' * crs d d') + (u0 * u) * crs d (toV2 rv))) (𝓝 0)
          (𝓝 (σ * (s0 * (T' * crs d d')))) := by
        have := c2.tendsto 0
        simpa using this
      have pos : 0 < σ * (s0 * (T' * crs d d')) := by
        have : σ * (s0 * (T' * crs d d')) = s0 * (T' * (σ * crs d d')) := by ring
        rw [this]; exact mul_pos hs00' (mul_pos hT' hturn)
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [t1.eventually (Metric.isOpen_ball.mem_nhds hs0b), t2.eventually_const_lt pos] with u b1 b2
      refine ⟨b1, ?_⟩
      rw [(pt s0 (u0 * u)).2]; exact b2
    obtain ⟨u, ⟨⟨hju, hp1⟩, hm1⟩, hu0⟩ := ((hj.and (evb 1)).and (evb (-1))).and self_mem_nhdsWithin |>.exists
    have hu0' : (0 : ℝ) < u := hu0
    simp only [one_mul, neg_one_mul] at hp1 hm1
    have hwind := hju.2.2
    rw [hside u, hside (-u)] at hwind
    have plus : crs d' (toV2 (P + s0 • v + u • rv - P)) = u * (T' * (d'.1 ^ 2 + d'.2 ^ 2)) := (pt s0 u).1
    have minus : crs d' (toV2 (P + s0 • v + (-u) • rv - P)) = -(u * (T' * (d'.1 ^ 2 + d'.2 ^ 2))) := by
      rw [(pt s0 (-u)).1]; ring
    have hK : 0 < u * (T' * (d'.1 ^ 2 + d'.2 ^ 2)) := mul_pos hu0' (mul_pos hT' hsq)
    rcases hσ1 with h1 | h1
    · refine ⟨P + s0 • v + (-u) • rv, ⟨⟨hm1.2, ?_⟩, hm1.1⟩, P + s0 • v + u • rv, ⟨⟨?_, hp1.2⟩, hp1.1⟩, ?_⟩
      · show 0 < -σ * crs d' (toV2 (P + s0 • v + (-u) • rv - P))
        rw [minus, h1]; linarith
      · show 0 < σ * crs d' (toV2 (P + s0 • v + u • rv - P))
        rw [plus, h1, one_mul]; exact hK
      · rw [hwind, h1]
    · refine ⟨P + s0 • v + u • rv, ⟨⟨hp1.2, ?_⟩, hp1.1⟩, P + s0 • v + (-u) • rv, ⟨⟨?_, hm1.2⟩, hm1.1⟩, ?_⟩
      · show 0 < -σ * crs d' (toV2 (P + s0 • v + u • rv - P))
        rw [plus, h1, neg_neg, one_mul]; exact hK
      · show 0 < σ * crs d' (toV2 (P + s0 • v + (-u) • rv - P))
        rw [minus, h1]; linarith
      · rw [hwind, h1]; ring
  obtain ⟨yA, hyA, yB, hyB, hjmp⟩ := jump
  -- tiles see the winding number of their cone
  have into : ∀ (t : Fin N) (S : Set Plane) (Pr : V2 → Prop),
      (∀ w : Plane, Pr (toV2 w) → ∀ s : ℝ, 0 < s → P + s • w ∈ Metric.ball P r → P + s • w ∈ S) →
      InCones D P t Pr → ∃ y ∈ S, y ∈ interior (D.tile t).carrier := by
    intro t S Pr hS ⟨w, hw, hint⟩
    have ev1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P + ρ • w ∈ Metric.ball P r := by
      have hc : Continuous fun ρ : ℝ => P + ρ • w := by fun_prop
      have : Tendsto (fun ρ : ℝ => P + ρ • w) (𝓝 0) (𝓝 P) := by
        have := hc.tendsto 0
        simpa using this
      exact (this.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds P hr)
    obtain ⟨ρ, ⟨b1, b2⟩, b0⟩ := ((ev1.and hint).and self_mem_nhdsWithin).exists
    exact ⟨_, hS w hw ρ b0 b1, b2⟩
  have scale : ∀ (c : ℝ) (e : V2) (w : Plane) (s : ℝ), 0 < s → 0 < c * crs e (toV2 w) →
      0 < c * crs e (toV2 (P + s • w - P)) := by
    intro c e w s s0 h
    rw [toV2_smul_sub, crs_smul_right]
    have : c * (s * crs e (toV2 w)) = s * (c * crs e (toV2 w)) := by ring
    rw [this]; exact mul_pos s0 h
  have wA : ∀ t ∈ A, C.wn t = WN.wind C.p (pc yA) := by
    intro t ht
    obtain ⟨y, hy, hyt⟩ := into t SA _ (fun w hw s s0 hb =>
      ⟨⟨scale σ d w s s0 hw.1, scale (-σ) d' w s s0 (by rw [← flipA]; exact hw.2)⟩, hb⟩) (hA t ht)
    exact C.wn_eq cA offA hy hyt hyA
  have wB : ∀ t ∉ A, (∃ k, (D.tile t).pts k = P) → C.wn t = WN.wind C.p (pc yB) := by
    intro t ht hv
    obtain ⟨y, hy, hyt⟩ := into t SB _ (fun w hw s s0 hb =>
      ⟨⟨scale σ d' w s s0 hw.1, scale σ d w s s0 hw.2⟩, hb⟩) (hB t ht hv)
    exact C.wn_eq cB offB hy hyt hyB
  -- sum
  set a := WN.wind C.p (pc yA) with ha
  have hg : C.g idx P = a * ∑ t, (chiAt D idx P t : ℝ) + σ * ∑ t ∈ Aᶜ, (chiAt D idx P t : ℝ) := by
    unfold Cyc.g
    have e : ∀ t, C.wn t * (chiAt D idx P t : ℝ) =
        a * (chiAt D idx P t : ℝ) + (if t ∈ Aᶜ then σ * (chiAt D idx P t : ℝ) else 0) := by
      intro t
      by_cases ht : t ∈ A
      · rw [wA t ht, if_neg (by simpa using ht), add_zero]
      · rw [if_pos (by simpa using ht)]
        by_cases hv : ∃ k, (D.tile t).pts k = P
        · rw [wB t ht hv, hjmp]; ring
        · rw [chiAt_nonvertex D idx (fun k hk => hv ⟨k, hk⟩)]; simp
    rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter, ← Finset.mul_sum]
  have z : ∑ t, (chiAt D idx P t : ℝ) = 0 := by exact_mod_cast sum_chiAt D idx hregc P
  have zc : ∑ t ∈ Aᶜ, (chiAt D idx P t : ℝ) = -∑ t ∈ A, (chiAt D idx P t : ℝ) := by
    have := Finset.sum_add_sum_compl A (fun t => (chiAt D idx P t : ℝ))
    rw [z] at this; linarith
  rw [hg, z, zc, mul_zero, zero_add]
  push_cast; ring

/-- **B2.**  The signed excesses of the turns of the cycle add up to zero (for every value of `alpha`). -/
theorem Cyc.excess_sum (A : Fin n → Finset (Fin N))
    (hA : ∀ i, ∀ t ∈ A i, InCones D (C.V (i + 1)) t fun w => 0 < (C.E i).sg * crs (C.E i).d w ∧
      0 < (C.E i).sg * crs w (C.E (i + 1)).d)
    (hB : ∀ i, ∀ t ∉ A i, (∃ k, (D.tile t).pts k = C.V (i + 1)) → InCones D (C.V (i + 1)) t
      fun w => 0 < (C.E i).sg * crs (C.E (i + 1)).d w ∧ 0 < (C.E i).sg * crs (C.E i).d w) :
    ∑ i, (C.E i).sg * ((∑ t ∈ A i, chiAt D idx (C.V (i + 1)) t : ℤ) : ℝ) = 0 := by
  have htot := C.g_total idx
  have hsub : (Finset.univ.image fun i : Fin n => C.V (i + 1)) ⊆ RG.vtxSet D.toRegionDissection := by
    intro P hP
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
    -- the head is a tiling vertex: the walk of the next edge starts at it
    obtain ⟨e1, L', hL⟩ := List.exists_cons_of_ne_nil (C.E (i + 1)).ne1
    have hmem : e1 ∈ (C.E (i + 1)).L1 := by rw [hL]; exact List.mem_cons_self ..
    obtain ⟨kk, f, g, hk, -⟩ := RG.walkT_mem_step (C.E (i + 1)).W1 e1 hmem
    have W := (C.E (i + 1)).W1
    rw [hL] at W
    exact RG.mem_vtxSet.mpr ⟨e1.1, kk, hk.trans (walkT_head W)⟩
  have hinj : Set.InjOn (fun i : Fin n => C.V (i + 1)) (Finset.univ : Finset (Fin n)) :=
    fun a _ b _ h => add_right_cancel (C.inj h)
  rw [← Finset.sum_subset hsub (fun P hP hn => C.g_off hidx hnc hregc hP (fun i h => hn
    (Finset.mem_image.mpr ⟨i - 1, Finset.mem_univ _, by rw [sub_add_cancel]; exact h.symm⟩))),
    Finset.sum_image hinj] at htot
  rw [Finset.sum_congr rfl fun i _ => C.g_on hidx hnc hregc i (A i) (hA i) (hB i), Finset.sum_neg_distrib,
    neg_eq_zero] at htot
  exact htot

end

/-! ## the conclusion -/

/-- `Gamma_a` has no directed cycle when `gamma = pi/2` and the corner counts are regular (any region with fans). -/
theorem Cyc.false [HasFansC D.toRegionDissection] (C : Cyc D n) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) (hab : slen D 0 ≠ slen D 1) (hac : slen D 0 ≠ slen D 2)
    (hγ : D.model.angleAt 2 = Real.pi / 2) (hregc : ∀ X, RG.cnt D idx X 0 = RG.cnt D idx X 1) : False := by
  have key := fun i : Fin n => head_turn D idx hidx hidxA hnc hab hac hγ hregc (C.E i) (C.E (i + 1))
  choose A hcrs harg hA hB using key
  have hexc := C.excess_sum hidx hnc hregc A hA hB
  -- every turning angle
  have hterm : ∀ i : Fin n, arg (U (C.E (i + 1)).d / U (C.E i).d) =
      ((C.E i).sg * ((∑ t ∈ A i, chiAt D idx (C.V (i + 1)) t : ℤ) : ℝ)) * D.model.angleAt 0 +
        ((C.E i).sg - (C.E (i + 1)).sg) * (Real.pi / 4) := by
    intro i
    have n1 : 0 < ‖cz (C.E i).d‖ := norm_pos_iff.2 (cz_ne (C.E i).hd)
    have n2 : 0 < ‖cz (C.E (i + 1)).d‖ := norm_pos_iff.2 (cz_ne (C.E (i + 1)).hd)
    have e : U (C.E (i + 1)).d / U (C.E i).d =
        ((‖cz (C.E i).d‖ / ‖cz (C.E (i + 1)).d‖ : ℝ) : ℂ) * (cz (C.E (i + 1)).d / cz (C.E i).d) := by
      unfold U
      have a1 : ((‖cz (C.E i).d‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n1.ne'
      have a2 : ((‖cz (C.E (i + 1)).d‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n2.ne'
      have a3 : cz (C.E i).d ≠ 0 := cz_ne (C.E i).hd
      rw [ofReal_div]
      generalize ‖cz (C.E i).d‖ = u at a1 ⊢
      generalize ‖cz (C.E (i + 1)).d‖ = w at a2 ⊢
      field_simp
    rw [e, arg_real_mul _ (div_pos n1 n2), harg i]
    have hq : (C.E i).sg * (if (C.E (i + 1)).left = (C.E i).left then (0 : ℝ) else 1) * (Real.pi / 2) =
        ((C.E i).sg - (C.E (i + 1)).sg) * (Real.pi / 4) := by
      unfold EdgeD.sg
      cases (C.E i).left <;> cases (C.E (i + 1)).left <;> simp <;> ring
    linear_combination hq
  have hsum : ∑ k : Fin n, arg (U (C.E k).d / U (C.E (k - 1)).d) = 0 := by
    have re : ∑ k : Fin n, arg (U (C.E k).d / U (C.E (k - 1)).d) =
        ∑ i : Fin n, arg (U (C.E (i + 1)).d / U (C.E i).d) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun k => arg (U (C.E k).d / U (C.E (k - 1)).d))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Equiv.coe_addRight]
      have h : (i + 1 - 1 : Fin n) = i := add_sub_cancel_right i 1
      have key : ∀ j : Fin n, j = i → arg (U (C.E (i + 1)).d / U (C.E j).d) = arg (U (C.E (i + 1)).d / U (C.E i).d) := by
        rintro j rfl; rfl
      exact key _ h
    rw [re, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hexc,
      zero_mul, zero_add, Finset.sum_sub_distrib]
    have : ∑ i : Fin n, (C.E (i + 1)).sg = ∑ i : Fin n, (C.E i).sg :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun k => (C.E k).sg)
    rw [this, sub_self, zero_mul]
  have hpi := Real.pi_pos
  rcases C.total_turning hidx hnc with h | h <;> rw [hsum] at h <;> linarith

/-- **In the setting of Laczkovich's Lemma 9.1 the graph `Gamma_a` has no edge.**  The hypotheses are exactly those of
`Wk78.lemma91_printed`. -/
theorem lemma91_Ga_empty {N M : ℕ} [NeZero M] (T : PolyTiling N M) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v)
    (hregc : ∀ X, cntR T.C idx X 0 = cntR T.C idx X 1)
    (hγ : angleAt T.C.model 2 = Real.pi / 2)
    (hnc : NotComb (slen T.C 0) (slen T.C 1) (slen T.C 2)) :
    ∀ X H : Plane, ¬ RG.GaEdge T.C.toRegionDissection (slen T.C 0) X H := by
  intro X H hXH
  haveI : HasFansC T.C.toRegionDissection := hasFansC_poly _ T.P T.region_eq
  have hidx := idx_dist_of_angle T.C idx hidxA
  have hab : slen T.C 0 ≠ slen T.C 1 := by
    intro e
    exact hnc 1 1 0 one_pos (by rw [e]; simp)
  have hac : slen T.C 0 ≠ slen T.C 2 := by
    intro e
    exact hnc 1 0 1 one_pos (by rw [e]; simp)
  obtain ⟨n, v, hn, -, -, hR, hper, hinj⟩ := lemma91_edge_on_cycle T idx hidxA hregc hγ hnc hXH
  haveI : NeZero n := ⟨hn.ne'⟩
  have hmod : ∀ m, v (m % n) = v m := fun m => Function.Periodic.map_mod_nat hper m
  have hsucc : ∀ i : Fin n, v ((i + 1 : Fin n)).val = v (i.val + 1) := by
    intro i
    have : ((i + 1 : Fin n)).val = (i.val + 1) % n := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [this, hmod]
  have hedge : ∀ i : Fin n, RG.GaEdge T.C.toRegionDissection (slen T.C 0) (v i.val) (v ((i + 1 : Fin n)).val) := by
    intro i
    rw [hsucc]
    exact hR i.val
  have E : ∀ i : Fin n, EdgeD T.C (v i.val) (v ((i + 1 : Fin n)).val) := fun i =>
    Classical.choice (exists_edgeD T.C (hedge i))
  have hturn : ∀ i : Fin n, 0 < (E i).sg * crs (E i).d (E (i + 1)).d := by
    intro i
    obtain ⟨-, h, -⟩ := head_turn T.C idx hidx hidxA hnc hab hac hγ (fun X => hregc X) (E i) (E (i + 1))
    exact h
  exact Cyc.false (D := T.C) (n := n)
    ⟨fun i => v i.val, fun a b h => Fin.ext (hinj a.isLt b.isLt h), E, hturn⟩ idx hidx hidxA hnc hab hac hγ
    (fun X => hregc X)

/-- The hypotheses of `lemma91_Ga_empty` are satisfiable (the 30-60-90 rectangle of `Wk78C`). -/
theorem lemma91_Ga_empty_instance (X H : Plane) :
    ¬ RG.GaEdge rTilingSqrt3.C.toRegionDissection (slen rTilingSqrt3.C 0) X H := by
  obtain ⟨idx, hA, hcnt⟩ : RegularPQ rTilingSqrt3.C := rDiss_regular one_pos (Real.sqrt_pos.mpr (by norm_num))
  exact lemma91_Ga_empty rTilingSqrt3 idx hA hcnt (rDiss_gamma one_pos (Real.sqrt_pos.mpr (by norm_num)))
    rTilingSqrt3_notComb X H

end Erdos634.Draft.LaczFormal.Wk106

#print axioms Erdos634.Draft.LaczFormal.Wk106.head_turn
#print axioms Erdos634.Draft.LaczFormal.Wk106.total_turning
#print axioms Erdos634.Draft.LaczFormal.Wk106.Cyc.parallel_meet
#print axioms Erdos634.Draft.LaczFormal.Wk106.Cyc.contact
#print axioms Erdos634.Draft.LaczFormal.Wk106.Cyc.excess_sum
#print axioms Erdos634.Draft.LaczFormal.Wk106.Cyc.false
#print axioms Erdos634.Draft.LaczFormal.Wk106.lemma91_Ga_empty
#print axioms Erdos634.Draft.LaczFormal.Wk106.lemma91_Ga_empty_instance
