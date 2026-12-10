import Erdos634.Draft.BeesonL74A
import Erdos634.Draft.BeesonFan4L75Real
import Erdos634.Draft.BeesonFan7Types

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i): `CornerStep` DERIVED from the corner fan (base corners `A`, `C`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Cor. 7.3, Lemma 7.5), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`corner_step_real`: for a real `CongruentDissection` and a target corner `k` whose angle equals the model angle `mA 0` (the base angle), with `mA 2` not a rational
multiple of `mA 0` and `mA 1 = mA 0 + mA 2` (the right angle), the unique tile at that corner has angle `mA 0` there (`base_index`, `corner_decomp`-style sum), its two
edges at the corner lie on the two sides through the corner, and they have lengths `{sideLen 0, sideLen 2}` (= `{a, c}`), so `CornerStep D (sideLen D 2) k` holds
(needs `sideLen 0 != sideLen 2`).  Printed hypothesis "beta < alpha or alpha irrational" is used in the irrational form only (`hirr`); the `beta < alpha` rational case is NOT
covered here (it needs a different `base_index`).  `cornerStep_inputs` gives `CornerStep` at `A` (k = 0) and `C` (k = 2) under the hypotheses of `Lemma75iInputs'`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan4 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.SideWall
  Erdos634.Draft.TheoremPConditional

namespace Erdos634.Draft.BeesonL73

variable {N : ℕ}

/-- an edge of the side-`k` walk with endpoint at a corner `V` of side `k`, as `OnSide` -/
theorem edge_at_corner (D : CongruentDissection N) (k : Fin 3) {V : Plane}
    (hV : V = D.target.pts k ∨ V = D.target.pts (k + 1)) :
    ∃ e : Fin N × Fin 3, OnSide D k e ∧ (V = (D.tile e.1).pts e.2 ∨ V = (D.tile e.1).pts (e.2 + 1)) := by
  obtain ⟨part, hcov, -, -⟩ := D.toDissection.side_walk k
  have hne : D.target.pts k ≠ D.target.pts (k + 1) := fun h => by
    have := D.target.indep.injective h
    revert this; fin_cases k <;> decide
  have hVseg : V ∈ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) := by
    rcases hV with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have hsub : ∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) := by
    intro e he
    rw [← hcov]
    exact Set.subset_iUnion₂ (s := fun e (_ : e ∈ part) => (D.tile e.1).edge e.2) e he
  have hmem := hVseg
  rw [← hcov] at hmem
  obtain ⟨e, he, hVe⟩ := Set.mem_iUnion₂.mp hmem
  have hx : (D.tile e.1).pts e.2 ∈ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) :=
    hsub e he (left_mem_segment ℝ _ _)
  have hy : (D.tile e.1).pts (e.2 + 1) ∈ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) :=
    hsub e he (right_mem_segment ℝ _ _)
  have hVe' : V ∈ segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := hVe
  refine ⟨e, ⟨wallFun_eq_zero D.target k hx,
    wallFun_eq_zero D.target k hy⟩, ?_⟩
  rcases hV with rfl | rfl
  · rcases seg_endpoint hne hx hy hVe' with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rw [segment_symm] at hx hy
    rcases seg_endpoint hne.symm hx hy hVe' with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem fin3_three : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide

/-- an edge cannot lie on two different sides `k`, `k+2` (the two endpoints would both be the corner) -/
theorem not_onSide_two (D : CongruentDissection N) (k : Fin 3) (e : Fin N × Fin 3)
    (h1 : OnSide D k e) (h2 : OnSide D (k + 2) e) : False := by
  obtain ⟨hx1, hy1⟩ := h1
  obtain ⟨hx2, hy2⟩ := h2
  have hk : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
  have hne : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := fun h => by
    have := (D.tile e.1).indep.injective h
    exact (show ∀ m : Fin 3, m ≠ m + 1 by decide) e.2 this
  apply hne
  refine D.target.basis.ext_elem (fun i => ?_)
  have hsx := D.target.basis.sum_coord_apply_eq_one (k := ℝ) ((D.tile e.1).pts e.2)
  have hsy := D.target.basis.sum_coord_apply_eq_one (k := ℝ) ((D.tile e.1).pts (e.2 + 1))
  have ax : D.target.basis.coord (k + 2) ((D.tile e.1).pts e.2) = 0 := by
    have := hx1; unfold wallFun at this; simpa using this
  have ay : D.target.basis.coord (k + 2) ((D.tile e.1).pts (e.2 + 1)) = 0 := by
    have := hy1; unfold wallFun at this; simpa using this
  have bx : D.target.basis.coord (k + 1) ((D.tile e.1).pts e.2) = 0 := by
    have := hx2; unfold wallFun at this; simpa [hk k] using this
  have by' : D.target.basis.coord (k + 1) ((D.tile e.1).pts (e.2 + 1)) = 0 := by
    have := hy2; unfold wallFun at this; simpa [hk k] using this
  have e3 : ∀ (k : Fin 3) (f : Fin 3 → ℝ), ∑ i, f i = f k + f (k + 1) + f (k + 2) := by
    intro k f; fin_cases k <;> simp [Fin.sum_univ_three] <;> ring
  rw [e3 k] at hsx hsy
  have hi : i = k ∨ i = k + 1 ∨ i = k + 2 := fin3_three k i
  rcases hi with rfl | rfl | rfl
  · linarith
  · rw [bx, by']
  · rw [ax, ay]


/-- at a target corner `V = pts k` a tile with local angle `tA D k` is the only tile containing `V` -/
theorem unique_tile_at (D : CongruentDissection N) (k : Fin 3) (i0 : Fin N)
    (hi0 : (D.tile i0).localAngle (D.target.pts k) = tA D k) :
    ∀ i', D.target.pts k ∈ (D.tile i').carrier → i' = i0 := by
  classical
  intro i' hi'
  by_contra hne
  have hsum := D.sum_localAngle_eq (D.target.pts k)
  rw [D.target.localAngle_vertex k] at hsum
  have hpos := Erdos634.MarchFlank.localAngle_ne_zero_of_mem (D.tile i') hi'
  have hnn := (D.tile i').localAngle_nonneg (D.target.pts k)
  have hle : ∑ i ∈ ({i0, i'} : Finset (Fin N)), (D.tile i).localAngle (D.target.pts k) ≤
      ∑ i, (D.tile i).localAngle (D.target.pts k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (D.tile i).localAngle_nonneg _)
  rw [Finset.sum_pair (Ne.symm hne), hi0, hsum] at hle
  have : (D.tile i').localAngle (D.target.pts k) ≤ 0 := by unfold tA at hle; linarith
  exact hpos (le_antisymm this hnn)

theorem fin3_facts : (∀ m : Fin 3, m ≠ m + 1) ∧ (∀ m : Fin 3, m ≠ m + 2) ∧ (∀ m : Fin 3, m + 1 ≠ m + 2) ∧
    (∀ m : Fin 3, m + 2 + 1 = m) ∧ (∀ m : Fin 3, m = m ∨ m = m + 2) := by decide

theorem edge_idx (v m : Fin 3) (h : v = m ∨ v = m + 1) : m = v ∨ m = v + 2 := by
  revert v m; decide

theorem key_model (D : CongruentDissection N) : ∀ u w : Fin 3, u ≠ 0 → w ≠ 0 → u ≠ w →
    (dist (D.model.pts 0) (D.model.pts u) = sideLen D 0 ∧ dist (D.model.pts w) (D.model.pts 0) = sideLen D 2) ∨
    (dist (D.model.pts 0) (D.model.pts u) = sideLen D 2 ∧ dist (D.model.pts w) (D.model.pts 0) = sideLen D 0) := by
  intro u w hu hw huw
  fin_cases u <;> fin_cases w
  all_goals first
    | exact absurd rfl hu
    | exact absurd rfl hw
    | exact absurd rfl huw
    | (left; exact ⟨rfl, by unfold sideLen; rfl⟩)
    | (right; exact ⟨by unfold sideLen; exact dist_comm _ _, dist_comm _ _⟩)

/-- **`CornerStep` at a base corner, derived.** -/
theorem corner_step_real (D : CongruentDissection N) (hirr : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0)
    (hγ : mA D 1 = mA D 0 + mA D 2) (k : Fin 3) (htA : tA D k = mA D 0) (hne : sideLen D 0 ≠ sideLen D 2) :
    CornerStep D (sideLen D 2) k := by
  classical
  obtain ⟨i, v, j', x, y, z, hv, hang, -, -⟩ := side_corner D k (V := D.target.pts k) (Or.inl rfl)
  have hθ : (D.tile i).localAngle (D.target.pts k) = mA D j' := by
    rw [← hv, Erdos634.Geometry.Tri.localAngle_vertex]; exact hang
  have hj' : j' = 0 := base_index D hirr hγ i j' k hθ htA
  subst hj'
  have hi0 : (D.tile i).localAngle (D.target.pts k) = tA D k := by rw [hθ, htA]
  have huniq := unique_tile_at D k i hi0
  have hmem : ∀ (e : Fin N × Fin 3), (D.target.pts k = (D.tile e.1).pts e.2 ∨ D.target.pts k = (D.tile e.1).pts (e.2 + 1)) →
      e.1 = i := by
    intro e he
    apply huniq
    rcases he with h | h <;> rw [h] <;> exact subset_convexHull ℝ _ ⟨_, rfl⟩
  obtain ⟨e1, h1, hv1⟩ := edge_at_corner D k (V := D.target.pts k) (Or.inl rfl)
  obtain ⟨e2, h2, hv2⟩ := edge_at_corner D (k + 2) (V := D.target.pts k)
    (Or.inr (by rw [fin3_facts.2.2.2.1 k]))
  have he1 := hmem e1 hv1
  have he2 := hmem e2 hv2
  have hne12 : e1 ≠ e2 := fun h => not_onSide_two D k e1 h1 (h ▸ h2)
  -- the tile vertex
  obtain ⟨σ, hσ, hd⟩ := Erdos634.Draft.BeesonFan.tile_sigma D i
  have hd10 : mA D 1 ≠ mA D 0 := by
    have : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
    intro h; linarith
  have hd20 : mA D 2 ≠ mA D 0 := fun h => hirr ⟨1, by simpa using h⟩
  have hvσ : v = σ 0 := by
    have h0 : (D.tile i).localAngle ((D.tile i).pts v) = mA D 0 := by rw [hv, hθ]
    obtain ⟨m, rfl⟩ := σ.surjective v
    rw [hσ m] at h0
    have : m = 0 := by
      fin_cases m
      · rfl
      · exact absurd h0 hd10
      · exact absurd h0 hd20
    rw [this]
  -- the two edge lengths at the corner
  set L1 := dist ((D.tile i).pts v) ((D.tile i).pts (v + 1)) with hL1
  set L2 := dist ((D.tile i).pts (v + 2)) ((D.tile i).pts v) with hL2
  have hL : (L1 = sideLen D 0 ∧ L2 = sideLen D 2) ∨ (L1 = sideLen D 2 ∧ L2 = sideLen D 0) := by
    set u := σ.symm (v + 1) with hu
    set w := σ.symm (v + 2) with hw
    have hσu : σ u = v + 1 := σ.apply_symm_apply _
    have hσw : σ w = v + 2 := σ.apply_symm_apply _
    have hu0 : u ≠ 0 := fun h => by rw [h, ← hvσ] at hσu; exact fin3_facts.1 v hσu
    have hw0 : w ≠ 0 := fun h => by rw [h, ← hvσ] at hσw; exact fin3_facts.2.1 v hσw
    have huw : u ≠ w := fun h => by rw [h] at hσu; exact fin3_facts.2.2.1 v (hσu.symm.trans hσw)
    have e1' : L1 = dist (D.model.pts 0) (D.model.pts u) := by
      rw [hd 0 u, ← hvσ, hσu]
    have e2' : L2 = dist (D.model.pts w) (D.model.pts 0) := by
      rw [hd w 0, ← hvσ, hσw]
    rw [e1', e2']
    exact key_model D u w hu0 hw0 huw
  have hlen : ∀ e : Fin N × Fin 3, e.1 = i → (e.2 = v ∨ e.2 = v + 2) →
      (e.2 = v → elen D e = L1) ∧ (e.2 = v + 2 → elen D e = L2) := by
    intro e hei he
    obtain ⟨e1, e2⟩ := e
    simp only at hei
    subst hei
    constructor
    · intro h; simp only at h; subst h; rfl
    · intro h; simp only at h; subst h; unfold elen; simp only; rw [fin3_facts.2.2.2.1]
  have idx : ∀ e : Fin N × Fin 3, e.1 = i →
      (D.target.pts k = (D.tile e.1).pts e.2 ∨ D.target.pts k = (D.tile e.1).pts (e.2 + 1)) → (e.2 = v ∨ e.2 = v + 2) := by
    intro e hei h
    obtain ⟨a, b⟩ := e
    simp only at hei h
    subst hei
    rcases h with h | h
    · exact edge_idx v b (Or.inl ((D.tile a).indep.injective (hv.trans h)))
    · exact edge_idx v b (Or.inr ((D.tile a).indep.injective (hv.trans h)))
  have i1 := idx e1 he1 hv1
  have i2 := idx e2 he2 hv2
  have l1 := hlen e1 he1 i1
  have l2 := hlen e2 he2 i2
  refine ⟨e1, e2, h1, h2, ?_⟩
  have same : e1.2 = e2.2 → False := fun h => hne12 (Prod.ext (he1.trans he2.symm) h)
  rcases i1 with p1 | p1 <;> rcases i2 with p2 | p2
  · exact (same (p1.trans p2.symm)).elim
  · rw [l1.1 p1, l2.2 p2]
    rcases hL with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; exact Or.inr ⟨hne, rfl⟩
    · rw [a, b]; exact Or.inl ⟨rfl, hne⟩
  · rw [l1.2 p1, l2.1 p2]
    rcases hL with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; exact Or.inl ⟨rfl, hne⟩
    · rw [a, b]; exact Or.inr ⟨hne, rfl⟩
  · exact (same (p1.trans p2.symm)).elim


theorem hirr_of_irrPi (D : CongruentDissection N) (h2 : IrrPi (mA D 2)) (hγ : mA D 1 = mA D 0 + mA D 2)
    (hr : mA D 1 = Real.pi / 2) : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0 := by
  rintro ⟨q, hq⟩
  have h0 : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have h2p : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
  have hq1 : (1 : ℝ) + q ≠ 0 := by
    intro h; rw [show (q : ℝ) = -1 by linarith] at hq; linarith
  apply h2
  refine ⟨q / (2 * (1 + q)), ?_⟩
  have hsum : mA D 0 * (1 + q) = Real.pi / 2 := by rw [← hr, hγ, hq]; ring
  have : mA D 0 = Real.pi / (2 * (1 + q)) := by field_simp; linarith
  rw [hq, this]; push_cast; field_simp

/-- **`CornerStep` at both base corners, under the hypotheses of `Lemma75iInputs'`.** -/
theorem cornerStep_inputs (D : CongruentDissection N) (hpy : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hang : D.target.angleAt 0 = D.model.angleAt 0) (hright : D.model.angleAt 1 = Real.pi / 2)
    (hirr2 : IrrPi (D.model.angleAt 2)) :
    CornerStep D (sideLen D 2) 0 ∧ CornerStep D (sideLen D 2) 2 := by
  have hr : mA D 1 = Real.pi / 2 := hright
  have hs := mA_sum D
  have hγ : mA D 1 = mA D 0 + mA D 2 := by linarith
  have hirr := hirr_of_irrPi D hirr2 hγ hr
  have hb : 0 < sideLen D 1 := by
    have : D.model.pts 1 ≠ D.model.pts 2 := fun h => by
      have := D.model.indep.injective h; exact absurd this (by decide)
    exact dist_pos.mpr this
  have hne : sideLen D 0 ≠ sideLen D 2 := by
    intro h; rw [h] at hpy; nlinarith
  have h0 : tA D 0 = mA D 0 := hang
  have h2 : tA D 2 = tA D 0 := by
    have hbaseeq : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
        EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) :=
      EuclideanGeometry.angle_eq_angle_of_dist_eq (by rw [dist_comm]; exact hiso)
    have : tA D 2 = EuclideanGeometry.angle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) := rfl
    rw [this, EuclideanGeometry.angle_comm]
    exact hbaseeq.symm
  exact ⟨corner_step_real D hirr hγ 0 h0 hne, corner_step_real D hirr hγ 2 (h2.trans h0) hne⟩

/-- A smaller package: `CornerStep` is a theorem here; `BoundaryAnalogue` and `hb` were the remaining conjuncts when this file was written.  Superseded: `BeesonL86E.lemma75iInputs'''_proved` proves the smaller package `Lemma75iInputs'''`. -/
def Lemma75iInputs'' : Prop :=
  ∀ {N : ℕ} (D : CongruentDissection N) {lam : ℝ}, Irrational lam → 0 < lam → 2 * lam ^ 2 = N →
    sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2 → sideLen D 2 = 1 →
    dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2) →
    D.target.angleAt 0 = D.model.angleAt 0 → D.model.angleAt 1 = Real.pi / 2 →
    IrrPi (D.model.angleAt 2) →
    BoundaryAnalogue D (sideLen D 2) ∧ ∃ e, OnSide D 0 e ∧ elen D e ≠ sideLen D 0

theorem inputs'_of_inputs'' (h : Lemma75iInputs'') : Lemma75iInputs' := by
  intro N D lam hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  obtain ⟨hB, hb⟩ := h D hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  obtain ⟨hA, hC⟩ := cornerStep_inputs D hpy hiso hang hright hirr2
  exact ⟨hB, hA, hC, hb⟩

theorem lemma75iStmt_of_inputs'' (h : Lemma75iInputs'') : Erdos634.BeesonMap36.Lemma75iStmt :=
  lemma75iStmt_of_inputs' (inputs'_of_inputs'' h)

/-! Non-vacuity: superseded; a real-tiling witness exists, `BeesonL88C.witness_instance` (N = 10, `lam = sqrt 5`; it satisfies every hypothesis of `Lemma75iInputs'''`, which has the same hypotheses as `Lemma75iInputs''`).  (The earlier statement that no witness is known was wrong.)  `corner_step_real` itself only needs a real `CongruentDissection` with `tA D k = mA D 0`, `mA D 1 = mA D 0 + mA D 2`
and `mA D 2` not a rational multiple of `mA D 0`; the rational case `beta < alpha` of the printed hypothesis is NOT covered (see internal notes). -/

#print axioms Erdos634.Draft.BeesonL73.lemma75iStmt_of_inputs''
#print axioms Erdos634.Draft.BeesonL73.edge_at_corner
#print axioms Erdos634.Draft.BeesonL73.not_onSide_two
#print axioms Erdos634.Draft.BeesonL73.unique_tile_at
#print axioms Erdos634.Draft.BeesonL73.corner_step_real
#print axioms Erdos634.Draft.BeesonL73.cornerStep_inputs

end Erdos634.Draft.BeesonL73
