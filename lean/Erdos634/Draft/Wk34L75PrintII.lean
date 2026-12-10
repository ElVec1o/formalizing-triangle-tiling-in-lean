import Mathlib
import Erdos634.Draft.Wk32L75Print
import Erdos634.Draft.BeesonMap36b

/-!
# Wk34: Beeson 1206.1974 v9, Lemma 7.5 (ii) as printed (any scale, any labelling)  (named gap W32-G1)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9, Lemma 7.5, Corollary 7.3), Beeson-Rosu, Laczkovich, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonL88.lemma75ii_proved` is in the normal position (`c = 1`, fixed labelling).  Here:

* `nf_explicit`: `BeesonMap36.normal_form`, re-run with the relabelling permutations given, so that the normalised dissection is the explicit term
  `scaleDissection p nu (relabel D)`.  The proof body is Beeson-Rosu-free bookkeeping copied from `BeesonMap36b.normal_form` (which only returns an
  existential and so loses the connection to the original tiles).
* `onSide_scaled_iff`, `elen_scaled`: `OnSide` and `elen` through relabelling (tiles are untouched, only the target is relabelled) and the homothety.
* `l75_printed_ii`: the printed statement: tile edges on the base of ANY labelled isosceles target, of ANY size, are all `c` edges, and no `c` edge lies on
  either leg.  `c` is the hypotenuse `oppLen` at the right-angle vertex.
-/

open scoped Classical

namespace Erdos634.Wk34

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.EdgeWordConversion
  Erdos634.Geometry.Row3.RP Erdos634.BeesonMap36 Erdos634.SideWall Erdos634.Draft.BeesonFan9

/-- the ten properties delivered by `normal_form` -/
def NFProps {N : ℕ} (D' : CongruentDissection N) (α β : ℝ) : Prop :=
  sideLen D' 0 ^ 2 + sideLen D' 1 ^ 2 = sideLen D' 2 ^ 2 ∧ sideLen D' 2 = 1 ∧
      dist (D'.target.pts 0) (D'.target.pts 1) = dist (D'.target.pts 1) (D'.target.pts 2) ∧
      D'.target.angleAt 0 = D'.model.angleAt 0 ∧
      D'.model.angleAt 0 = β ∧ D'.model.angleAt 1 = Real.pi / 2 ∧ D'.model.angleAt 2 = α ∧
      D'.target.angleAt 0 = β ∧ D'.target.angleAt 2 = β ∧ D'.target.angleAt 1 = 2 * α

theorem nf_explicit {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ρ κ : Equiv.Perm (Fin 3))
    (r0 : D.model.angleAt (ρ 0) = α) (r1 : D.model.angleAt (ρ 1) = β) (r2 : D.model.angleAt (ρ 2) = Real.pi / 2)
    (k0 : D.target.angleAt (κ 0) = β) (k1 : D.target.angleAt (κ 1) = β) (k2 : D.target.angleAt (κ 2) = 2 * α) :
    ∃ (ν : ℝ) (p : Plane) (hν : 0 < ν), ν * dist (D.model.pts (ρ 0)) (D.model.pts (ρ 1)) = 1 ∧
      NFProps (Erdos634.Realizable.scaleDissection p ν hν.ne'
        ((relabelModel D (ρ * cyc)).relabelTarget' (κ * Equiv.swap 1 2))) α β := by
  obtain ⟨c1v, c2v, c3v⟩ := cyc_vals
  set τ : Equiv.Perm (Fin 3) := ρ * cyc with hτ
  set σ : Equiv.Perm (Fin 3) := κ * Equiv.swap 1 2 with hσ
  set D1 := (relabelModel D τ).relabelTarget' σ with hD1
  have m0 : D1.model.angleAt 0 = β := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl)]
    simpa [hτ, c1v] using r1
  have m1 : D1.model.angleAt 1 = Real.pi / 2 := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl)]
    simpa [hτ, c2v] using r2
  have m2 : D1.model.angleAt 2 = α := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl)]
    simpa [hτ, c3v] using r0
  have s12 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
      (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have t0 : D1.target.angleAt 0 = β := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl)]
    simpa [hσ, s12.1] using k0
  have t1 : D1.target.angleAt 1 = 2 * α := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl)]
    simpa [hσ, s12.2.1] using k2
  have t2 : D1.target.angleAt 2 = β := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl)]
    simpa [hσ, s12.2.2] using k1
  -- positive hypotenuse
  have hc0 : 0 < sideLen D1 2 := by
    have : sideLen D1 2 = dist (D1.model.pts 2) (D1.model.pts 0) := by
      show dist (D1.model.pts 2) (D1.model.pts (2 + 1)) = _
      rfl
    rw [this]
    exact dist_pos.mpr (fun h => by have := D1.model.indep.injective h; exact absurd this (by decide))
  set ν : ℝ := 1 / sideLen D1 2 with hν
  have hν0 : 0 < ν := by positivity
  set D' := Erdos634.Realizable.scaleDissection (D1.model.pts 0) ν hν0.ne' D1 with hD'
  have hmd : ∀ i j : Fin 3, dist (D'.model.pts i) (D'.model.pts j) = ν * dist (D1.model.pts i) (D1.model.pts j) := by
    intro i j
    rw [hD', Erdos634.Realizable.scaleDissection_model_pts, Erdos634.Realizable.scaleDissection_model_pts,
      Erdos634.Realizable.homothetyEquiv_dist, abs_of_pos hν0]
  have htd : ∀ i j : Fin 3, dist (D'.target.pts i) (D'.target.pts j) = ν * dist (D1.target.pts i) (D1.target.pts j) := by
    intro i j
    rw [hD', Erdos634.Realizable.scaleDissection_target_pts, Erdos634.Realizable.scaleDissection_target_pts,
      Erdos634.Realizable.homothetyEquiv_dist, abs_of_pos hν0]
  have hmo : ∀ j, D'.model.oppLen j = ν * D1.model.oppLen j := fun j => hmd _ _
  have hto : ∀ j, D'.target.oppLen j = ν * D1.target.oppLen j := fun j => htd _ _
  have ma := fun j => angleAt_of_scaled D1.model D'.model ν hν0 hmo j
  have ta := fun j => angleAt_of_scaled D1.target D'.target ν hν0 hto j
  -- Pythagoras on D1: right angle at m1, hypotenuse oppLen 1
  have hp0 : 0 < D1.model.oppLen 0 := D1.model.oppLen_pos 0
  have hp2 : 0 < D1.model.oppLen 2 := D1.model.oppLen_pos 2
  have hcos := Erdos634.Draft.G3CAng.cos_angleAt_opp D1.model 1 (by simpa using hp2) (by simpa using hp0)
  rw [m1, Real.cos_pi_div_two] at hcos
  have hpy : D1.model.oppLen 2 ^ 2 + D1.model.oppLen 0 ^ 2 = D1.model.oppLen 1 ^ 2 := by
    have hd : 2 * D1.model.oppLen (1 + 1) * D1.model.oppLen (1 + 2) ≠ 0 := by
      have : (1 : Fin 3) + 1 = 2 := rfl
      have h2 : (1 : Fin 3) + 2 = 0 := rfl
      rw [this, h2]; positivity
    have h := (div_eq_zero_iff.mp hcos.symm).resolve_right hd
    have e1 : (1 : Fin 3) + 1 = 2 := rfl
    have e2 : (1 : Fin 3) + 2 = 0 := rfl
    rw [e1, e2] at h
    linarith
  -- isosceles on D1: angles at 0 and 2 equal => opposite sides equal
  have hiso1 : D1.target.oppLen 2 = D1.target.oppLen 0 := by
    have hs := D1.target.lawSin 0 2
    have a0 : Real.sin (D1.target.angleAt 0) = Real.sin (D1.target.angleAt 2) := by rw [t0, t2]
    have hsp : 0 < Real.sin (D1.target.angleAt 0) :=
      Erdos634.Geometry.A1Field.sin_angle_pos D1.target 0
    rw [← a0] at hs
    have := mul_right_cancel₀ hsp.ne' (by linarith [hs] : D1.target.oppLen 0 * Real.sin (D1.target.angleAt 0) = D1.target.oppLen 2 * Real.sin (D1.target.angleAt 0))
    exact this.symm
  have hs : sideLen D1 2 = dist (D.model.pts (ρ 0)) (D.model.pts (ρ 1)) := by
    show dist (D1.model.pts 2) (D1.model.pts (2 + 1)) = _
    rw [show (2 : Fin 3) + 1 = 0 from rfl]
    show dist (D.model.pts (τ 2)) (D.model.pts (τ 0)) = _
    simp only [hτ, Equiv.Perm.mul_apply, c1v, c3v]
  refine ⟨ν, D1.model.pts 0, hν0, ?_, ?_⟩
  · rw [← hs, hν]
    field_simp
  show NFProps D' α β
  unfold NFProps
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- sides
    have e0 : sideLen D' 0 = D'.model.oppLen 2 := rfl
    have e1 : sideLen D' 1 = D'.model.oppLen 0 := rfl
    have e2 : sideLen D' 2 = D'.model.oppLen 1 := rfl
    rw [e0, e1, e2, hmo, hmo, hmo]
    have : ν ^ 2 * (D1.model.oppLen 2 ^ 2 + D1.model.oppLen 0 ^ 2) = ν ^ 2 * D1.model.oppLen 1 ^ 2 := by rw [hpy]
    nlinarith
  · have e2 : sideLen D' 2 = D'.model.oppLen 1 := rfl
    have e2' : sideLen D1 2 = D1.model.oppLen 1 := rfl
    rw [e2, hmo, ← e2', hν]
    field_simp
  · have e0 : dist (D'.target.pts 0) (D'.target.pts 1) = D'.target.oppLen 2 := rfl
    have e1 : dist (D'.target.pts 1) (D'.target.pts 2) = D'.target.oppLen 0 := rfl
    rw [e0, e1, hto, hto, hiso1]
  · rw [ta 0, ma 0, t0, m0]
  · rw [ma 0, m0]
  · rw [ma 1, m1]
  · rw [ma 2, m2]
  · rw [ta 0, t0]
  · rw [ta 2, t2]
  · rw [ta 1, t1]


/-- `OnSide` is "both endpoints on the target's edge" (the wall functional vanishes exactly there on the carrier). -/
theorem onSide_iff_edge {N : ℕ} (D : CongruentDissection N) (k : Fin 3) (e : Fin N × Fin 3) :
    OnSide D k e ↔ (D.tile e.1).pts e.2 ∈ D.target.edge k ∧ (D.tile e.1).pts (e.2 + 1) ∈ D.target.edge k := by
  have h1 : (D.tile e.1).pts e.2 ∈ D.target.carrier :=
    tile_subset_target D.toDissection e.1 (subset_convexHull ℝ _ ⟨e.2, rfl⟩)
  have h2 : (D.tile e.1).pts (e.2 + 1) ∈ D.target.carrier :=
    tile_subset_target D.toDissection e.1 (subset_convexHull ℝ _ ⟨e.2 + 1, rfl⟩)
  constructor
  · rintro ⟨a, b⟩
    exact ⟨wallFun_face _ _ h1 a, wallFun_face _ _ h2 b⟩
  · rintro ⟨a, b⟩
    exact ⟨wallFun_eq_zero _ _ a, wallFun_eq_zero _ _ b⟩

theorem mem_segment_map (h : Plane ≃ᵃ[ℝ] Plane) (x a b : Plane) :
    h x ∈ segment ℝ (h a) (h b) ↔ x ∈ segment ℝ a b := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, e⟩
    refine ⟨t, ht, h.injective ?_⟩
    rw [← e]
    have := AffineMap.apply_lineMap h.toAffineMap a b t
    simpa using this.symm
  · rintro ⟨t, ht, e⟩
    refine ⟨t, ht, ?_⟩
    rw [← e]
    have := AffineMap.apply_lineMap h.toAffineMap a b t
    simpa using this

theorem onSide_scaled_iff {N : ℕ} (D1 : CongruentDissection N) (p : Plane) (ν : ℝ) (hν : ν ≠ 0) (s : Fin 3)
    (e : Fin N × Fin 3) :
    OnSide (Erdos634.Realizable.scaleDissection p ν hν D1) s e ↔
      (D1.tile e.1).pts e.2 ∈ segment ℝ (D1.target.pts s) (D1.target.pts (s + 1)) ∧
      (D1.tile e.1).pts (e.2 + 1) ∈ segment ℝ (D1.target.pts s) (D1.target.pts (s + 1)) := by
  rw [onSide_iff_edge]
  show (Erdos634.Realizable.homothetyEquiv p ν hν ((D1.tile e.1).pts e.2)) ∈
      segment ℝ (Erdos634.Realizable.homothetyEquiv p ν hν (D1.target.pts s))
        (Erdos634.Realizable.homothetyEquiv p ν hν (D1.target.pts (s + 1))) ∧
    (Erdos634.Realizable.homothetyEquiv p ν hν ((D1.tile e.1).pts (e.2 + 1))) ∈
      segment ℝ (Erdos634.Realizable.homothetyEquiv p ν hν (D1.target.pts s))
        (Erdos634.Realizable.homothetyEquiv p ν hν (D1.target.pts (s + 1))) ↔ _
  rw [mem_segment_map, mem_segment_map]

theorem elen_scaled {N : ℕ} (D1 : CongruentDissection N) (p : Plane) (ν : ℝ) (hν : 0 < ν) (e : Fin N × Fin 3) :
    elen (Erdos634.Realizable.scaleDissection p ν hν.ne' D1) e = ν * elen D1 e := by
  unfold elen
  show dist (Erdos634.Realizable.homothetyEquiv p ν hν.ne' ((D1.tile e.1).pts e.2))
    (Erdos634.Realizable.homothetyEquiv p ν hν.ne' ((D1.tile e.1).pts (e.2 + 1))) = _
  rw [Erdos634.Realizable.homothetyEquiv_dist, abs_of_pos hν]

theorem dist_eq_oppLen (T : Erdos634.Geometry.Tri) (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    dist (T.pts a) (T.pts b) = T.oppLen c := by
  unfold Tri.oppLen
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [dist_comm] <;> exact dist_comm _ _

/-- **Beeson 1206.1974 v9, Lemma 7.5 (ii), as printed.**  A real `CongruentDissection` (any `N`, any scale, reflections, any vertex labelling) with tile
angles `(alpha, beta, pi/2)`; target isosceles with apex `v` (angle `2 alpha`) and base angles `beta` at `v+1`, `v+2`; `beta not in {pi/6, pi/4, pi/3}`;
`sqrt (N/2)` irrational.  Let `c` be the hypotenuse (`oppLen` at the right-angle vertex `l`).  Then every tile edge on the base side (`v+1`, joining
`v+1`, `v+2`) has length `c`, and no tile edge on either leg (sides `v`, `v+2`) has length `c`. -/
theorem l75_printed_ii {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (v : Fin 3) (hv : D.target.angleAt v = 2 * α) (hb1 : D.target.angleAt (v + 1) = β)
    (hb2 : D.target.angleAt (v + 2) = β)
    (h6 : β ≠ Real.pi / 6) (h4 : β ≠ Real.pi / 4) (h3 : β ≠ Real.pi / 3)
    (hirr : Irrational (Real.sqrt ((N : ℝ) / 2))) (l : Fin 3) (hl : D.model.angleAt l = Real.pi / 2) :
    (∀ e, OnSide D (v + 1) e → elen D e = D.model.oppLen l) ∧
    (∀ e, OnSide D v e → elen D e ≠ D.model.oppLen l) ∧
    (∀ e, OnSide D (v + 2) e → elen D e ≠ D.model.oppLen l) := by
  classical
  have key : ∀ v : Fin 3, v + 1 + 1 = v + 2 ∧ v + 1 + 2 = v ∧ v + 2 + 1 = v := by decide
  have hσv : ∀ v : Fin 3, (((Equiv.addLeft (v + 1) : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 : Equiv.Perm (Fin 3))) 0 = v + 1 ∧
      (((Equiv.addLeft (v + 1) : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 : Equiv.Perm (Fin 3))) 1 = v ∧
      (((Equiv.addLeft (v + 1) : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 : Equiv.Perm (Fin 3))) 2 = v + 2 := by decide
  have hκv : ∀ v : Fin 3, (Equiv.addLeft (v + 1) : Equiv.Perm (Fin 3)) 0 = v + 1 ∧
      (Equiv.addLeft (v + 1) : Equiv.Perm (Fin 3)) 1 = v + 2 ∧
      (Equiv.addLeft (v + 1) : Equiv.Perm (Fin 3)) 2 = v := by decide
  obtain ⟨ρ, r0, r1, r2⟩ := ht
  set κ : Equiv.Perm (Fin 3) := Equiv.addLeft (v + 1) with hκ
  obtain ⟨κ0, κ1, κ2⟩ := hκv v
  have k0 : D.target.angleAt (κ 0) = β := by rw [κ0]; exact hb1
  have k1 : D.target.angleAt (κ 1) = β := by rw [κ1]; exact hb2
  have k2 : D.target.angleAt (κ 2) = 2 * α := by rw [κ2]; exact hv
  obtain ⟨ν, p, hν, hνc, hP⟩ := nf_explicit D ρ κ r0 r1 r2 k0 k1 k2
  set D1 := (relabelModel D (ρ * cyc)).relabelTarget' (κ * Equiv.swap 1 2) with hD1
  set D' := Erdos634.Realizable.scaleDissection p ν hν.ne' D1 with hD'
  obtain ⟨hpy, hc1, hiso, hang, m0, m1, m2, t0, t2, t1⟩ := hP
  have hN0 : 0 < N := N_pos D
  have hα0 : 0 < α := by rw [← m2]; exact Erdos634.MarchFlank.cornerAngle_pos D'.model 2
  have hsum := D'.model.angleAt_sum
  rw [m0, m1, m2] at hsum
  have hpi := Real.pi_pos
  have hβα : β = Real.pi / 2 - α := by linarith
  have hg : TgtAngles D β β (2 * α) := ⟨κ, k0, k1, k2⟩
  have hIrr : IrrPi α := Erdos634.Wk32.irrPi_alpha_of_print D ⟨ρ, r0, r1, r2⟩ hg h6 h4 h3 hirr hβα
  have hlam0 : 0 < Real.sqrt ((N : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hlam : 2 * Real.sqrt ((N : ℝ) / 2) ^ 2 = N := by
    rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨s2, s0, s1⟩ := Erdos634.Draft.BeesonL88.lemma75ii_proved D' hirr hlam0 hlam hpy hc1 hiso hang m1
    (by rw [m2]; exact hIrr)
  -- the hypotenuse
  have hlρ : l = ρ 2 := by
    by_contra hne
    have hsum0 := D.model.angleAt_sum
    have e1 : 0 < D.model.angleAt 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
    have e2 : 0 < D.model.angleAt 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
    have e3 : 0 < D.model.angleAt 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
    have hf : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    have two : ∀ a b : Fin 3, a ≠ b → D.model.angleAt a = Real.pi / 2 → D.model.angleAt b = Real.pi / 2 → False := by
      intro a b hab ha hb
      rcases hf a with rfl | rfl | rfl <;> rcases hf b with rfl | rfl | rfl <;>
        first | exact hab rfl | linarith
    exact two l (ρ 2) hne hl r2
  have hcc : D.model.oppLen l = dist (D.model.pts (ρ 0)) (D.model.pts (ρ 1)) := by
    rw [hlρ, dist_eq_oppLen D.model (ρ 0) (ρ 1) (ρ 2) (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
      (ρ.injective.ne (by decide))]
  have hel : ∀ e, (elen D' e = sideLen D' 2 ↔ elen D e = D.model.oppLen l) := by
    intro e
    rw [elen_scaled D1 p ν hν e, hc1, hcc]
    have : elen D1 e = elen D e := rfl
    rw [this]
    constructor
    · intro h; nlinarith [hνc, hν]
    · intro h; rw [h]; exact hνc
  have hel' : ∀ e, (elen D' e ≠ sideLen D' 2 ↔ elen D e ≠ D.model.oppLen l) := fun e => not_congr (hel e)
  have hσ := hσv v
  have side : ∀ s : Fin 3, ∀ e, OnSide D' s e ↔
      ((D.tile e.1).pts e.2 ∈ segment ℝ (D.target.pts (((κ * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) s))
          (D.target.pts (((κ * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) (s + 1))) ∧
        (D.tile e.1).pts (e.2 + 1) ∈ segment ℝ (D.target.pts (((κ * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) s))
          (D.target.pts (((κ * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) (s + 1)))) :=
    fun s e => onSide_scaled_iff D1 p ν hν.ne' s e
  have orig : ∀ k : Fin 3, ∀ e, OnSide D k e ↔
      ((D.tile e.1).pts e.2 ∈ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) ∧
        (D.tile e.1).pts (e.2 + 1) ∈ segment ℝ (D.target.pts k) (D.target.pts (k + 1))) :=
    fun k e => onSide_iff_edge D k e
  have e2 : ∀ e, OnSide D' 2 e ↔ OnSide D (v + 1) e := by
    intro e
    rw [side, orig, show (2 : Fin 3) + 1 = 0 from rfl, hσ.1, hσ.2.2, (key v).1, segment_symm]
  have e0 : ∀ e, OnSide D' 0 e ↔ OnSide D v e := by
    intro e
    rw [side, orig, show (0 : Fin 3) + 1 = 1 from rfl, hσ.1, hσ.2.1, segment_symm]
  have e1 : ∀ e, OnSide D' 1 e ↔ OnSide D (v + 2) e := by
    intro e
    rw [side, orig, show (1 : Fin 3) + 1 = 2 from rfl, hσ.2.1, hσ.2.2, (key v).2.2, segment_symm]
  refine ⟨fun e he => (hel e).1 (s2 e ((e2 e).2 he)), fun e he => (hel' e).1 (s0 e ((e0 e).2 he)),
    fun e he => (hel' e).1 (s1 e ((e1 e).2 he))⟩

end Erdos634.Wk34

#print axioms Erdos634.Wk34.nf_explicit
#print axioms Erdos634.Wk34.l75_printed_ii
