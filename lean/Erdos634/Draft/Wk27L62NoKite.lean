import Mathlib
import Erdos634.Draft.Wk26L62Kite
import Erdos634.Draft.LaczFormalIIcWN127
import Erdos634.Draft.LaczFormalIIcWN87
import Erdos634.Draft.LaczFormalIIcWN75
import Erdos634.Draft.LaczFormalIIcGenWitK

/-!
# Wk27L62NoKite: Laczkovich, DCG 48 (2012), Lemma 6.2, first clause "alpha != beta: there are no kites", for ALL kite pairs (`GKite`) (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 6.2, Lemma 4.8), Beeson, Beeson-Zhang.

What was missing (Wk26): `iicNoKites_proved : kiteB = empty` speaks about kite VERTICES of type (B) (no straight line of tile sides) under `AngGen`; the printed clause is about every kite PAIR.
New here (the bridge): `no_gkite_of_angGen`: under the same hypothesis block as `iicNoKites_proved`, there is NO edge of Gamma_kite at all, `forall X Y, not GKite T.C idx X Y`.
Proof: a Gamma_kite edge lies on a closed injective Gamma_kite chain (`gkite_cycle_exists`, WN75), whose polygon is simple with at least 3 vertices (`gkite_cycle_simple`); a simple polygon has a vertex of nonzero
exterior angle (`exists_corner`, WN73); at such a vertex of the chain there is no straight line of tile sides (`gkite_cycle_straight_iff`, WN87); it is a tile vertex starting a kite edge, so it lies in `kiteB`,
contradicting `iicNoKites_proved`.  (The printed text does not discuss the type-(A) kite vertices; the corner-polygon repair of WN71-73 is exactly this step.)

* `lemma62_alpha_ne_beta_print`: the printed clause in the printed context (`PolyTiling`, `RegularPQ`, `gamma < pi/2`, `gamma != pi/3`, `Comm a b`, `not Comm a c`, `P = N` as in `lemma63_print`),
  `alpha != beta`: `CaseC` is derived, and no kite pair exists.  The ONE hypothesis beyond the printed text: `alpha != pi/2` and `beta != pi/2` (the generic-angle block `AngGen` of the Lean chain, which
  the proof of Fig. 5 / straight-line counting uses).  `gamma != alpha`, `gamma != beta` are DERIVED (from `not Comm a c`, `Comm a b`).
* `lemma62_ne_witness`: the hypotheses are satisfied by the 204-tile octagon of `GenWit` (alpha != beta, no right angle at alpha, beta), and the conclusion (no kite pair) is obtained.

NAMED GAP (exact): the right-angle subcases `alpha = pi/2` or `beta = pi/2` with `alpha != beta` (not excluded by the printed hypotheses): the Lean chain WN1-WN127 (`straight_run_arith`, `Fan6`, `AngGen`) assumes no right angle; a
right angle makes two equal consecutive corners a straight line (`2 alpha = pi`), so the straight-line counting of Fig. 5 changes.  Not attempted here.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.RG
  Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.Wk27L62NoKite

/-- The bridge: no edge of Gamma_kite exists under the block of `iicNoKites_proved`. -/
theorem no_gkite_of_angGen {N M : ℕ} [NeZero M] (T : PolyTiling N M) (idx : Fin N → Equiv.Perm (Fin 3)) (hC : CaseC T.C idx)
    (h1 : angleAt T.C.model 2 < Real.pi / 2) (h3 : angleAt T.C.model 2 ≠ Real.pi / 3)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2))
    (hAng : AngGen (fun l => T.C.model.angleAt l))
    (hcor : ∀ j : Fin M, cnt T.C idx (T.P.v j) 0 = 1 ∧ cnt T.C idx (T.P.v j) 1 = 1 ∧ cnt T.C idx (T.P.v j) 2 = 0) :
    ∀ X Y : Plane, ¬ GKite T.C idx X Y := by
  intro X Y hk
  haveI : HasFansC T.C.toRegionDissection := hasFansC_poly _ T.P T.region_eq
  obtain ⟨m, hm, C, -, hinj, hCy⟩ := gkite_cycle_exists T.C T.P T.region_eq idx hC hab hac h1 h3 hk
  haveI : NeZero N := ⟨by obtain ⟨i, -⟩ := hCy 0; exact (Fin.pos i).ne'⟩
  obtain ⟨hm3, hs⟩ := gkite_cycle_simple T.C idx C hCy hinj
  have hsC := (Erdos634.Draft.LaczFormal.WN.simplePolyP_iff C).1 hs
  have hinjC : Function.Injective (fun k => Erdos634.Draft.LaczFormal.WN.toC (C k)) :=
    fun a b h => hinj (Erdos634.Draft.LaczFormal.WN.toC.injective h)
  obtain ⟨m', hm', q, hq3, -, -, hext, -, hcorner⟩ :=
    Erdos634.Draft.LaczFormal.WN.exists_corner (fun k => Erdos634.Draft.LaczFormal.WN.toC (C k)) hsC hinjC hm3
  obtain ⟨k, -, hextk⟩ := hcorner 0
  have hne : Erdos634.Draft.LaczFormal.WN.extAng (fun k => Erdos634.Draft.LaczFormal.WN.toC (C k)) k ≠ 0 := by
    rw [← hextk]; exact hext 0
  have hns : ¬ StraightAt T.C (C k) := fun hS =>
    hne ((gkite_cycle_straight_iff T.C T.P T.region_eq idx hC h1 h3 hAng C hCy k).1 hS)
  have hKB : C k ∈ kiteB T.C idx := by
    unfold kiteB
    rw [Finset.mem_filter]
    refine ⟨?_, ⟨C (k + 1), hCy k⟩, hns⟩
    obtain ⟨i, j, d, kk, f, kk', f', hij, hS1, hS2, hX, hY, -⟩ := hCy k
    exact mem_vtxSet.2 ⟨i, kk, hX⟩
  have hempty := iicNoKites_proved N M T idx hC h1 h3 hab hac hAng hcor
  rw [hempty] at hKB
  exact absurd hKB (Finset.notMem_empty _)

/-! ## derived angle inequalities -/

theorem model_ncol (M : Tri) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({M.pts a, M.pts b, M.pts c} : Set Plane) := by
  have h1 := affineIndependent_iff_not_collinear.mp M.indep
  have e : Set.range M.pts = {M.pts a, M.pts b, M.pts c} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have : ∀ a b c k : Fin 3, a ≠ b → a ≠ c → b ≠ c → (k = a ∨ k = b ∨ k = c) := by decide
      rcases this a b c k hab hac hbc with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  rwa [e] at h1

/-- `alpha = gamma` forces `a = c` (isosceles). -/
theorem slen_eq_of_angle02 {N : ℕ} (D : CongruentRegionDissection N) (h : D.model.angleAt 0 = D.model.angleAt 2) : slen D 0 = slen D 2 := by
  have hne := model_ncol D.model (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide)
  have hpi : EuclideanGeometry.angle (V := Plane) (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) ≠ Real.pi :=
    EuclideanGeometry.angle_ne_pi_of_not_collinear (by
      intro hc; apply hne
      have : ({D.model.pts 2, D.model.pts 1, D.model.pts 0} : Set Plane) = {D.model.pts 1, D.model.pts 2, D.model.pts 0} := by
        ext x; simp; tauto
      rwa [this] at hc)
  have a0 : D.model.angleAt 0 = EuclideanGeometry.angle (V := Plane) (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) := rfl
  have a2 : D.model.angleAt 2 = EuclideanGeometry.angle (V := Plane) (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) := rfl
  have h' : EuclideanGeometry.angle (V := Plane) (D.model.pts 1) (D.model.pts 2) (D.model.pts 0)
      = EuclideanGeometry.angle (V := Plane) (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) := by
    rw [← a0, h, a2, EuclideanGeometry.angle_comm]
  have := EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi h' hpi
  show dist (D.model.pts (0 + 1)) (D.model.pts (0 + 2)) = dist (D.model.pts (2 + 1)) (D.model.pts (2 + 2))
  have e1 : ((0 : Fin 3) + 1) = 1 := by decide
  have e2 : ((0 : Fin 3) + 2) = 2 := by decide
  have e3 : ((2 : Fin 3) + 1) = 0 := by decide
  have e4 : ((2 : Fin 3) + 2) = 1 := by decide
  rw [e1, e2, e3, e4]
  rw [this, dist_comm]

/-- `beta = gamma` forces `b = c` (isosceles). -/
theorem slen_eq_of_angle12 {N : ℕ} (D : CongruentRegionDissection N) (h : D.model.angleAt 1 = D.model.angleAt 2) : slen D 1 = slen D 2 := by
  have hne := model_ncol D.model (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have b1 : D.model.angleAt 1 = EuclideanGeometry.angle (V := Plane) (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) := rfl
  have b2 : D.model.angleAt 2 = EuclideanGeometry.angle (V := Plane) (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) := rfl
  have h' : EuclideanGeometry.angle (V := Plane) (D.model.pts 0) (D.model.pts 1) (D.model.pts 2)
      = EuclideanGeometry.angle (V := Plane) (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) := by
    rw [← b2, ← h, b1, EuclideanGeometry.angle_comm]
  have hpi : EuclideanGeometry.angle (V := Plane) (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) ≠ Real.pi :=
    EuclideanGeometry.angle_ne_pi_of_not_collinear (by
      intro hc; apply hne
      have : ({D.model.pts 1, D.model.pts 0, D.model.pts 2} : Set Plane) = {D.model.pts 0, D.model.pts 1, D.model.pts 2} := by
        ext x; simp; tauto
      rwa [this] at hc)
  have := EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi h' hpi
  show dist (D.model.pts (1 + 1)) (D.model.pts (1 + 2)) = dist (D.model.pts (2 + 1)) (D.model.pts (2 + 2))
  have e1 : ((1 : Fin 3) + 1) = 2 := by decide
  have e2 : ((1 : Fin 3) + 2) = 0 := by decide
  have e3 : ((2 : Fin 3) + 1) = 0 := by decide
  have e4 : ((2 : Fin 3) + 2) = 1 := by decide
  rw [e1, e2, e3, e4]
  rw [dist_comm (D.model.pts 2) (D.model.pts 0)]
  exact this.symm

/-! ## the printed clause -/

theorem sum_angles {N : ℕ} (C : CongruentRegionDissection N) :
    angleAt C.model 0 + angleAt C.model 1 + angleAt C.model 2 = Real.pi :=
  Erdos634.Draft.LaczFormal.angleAt_sum C.model

set_option maxHeartbeats 1600000 in
/-- the angle-preserving vertex correspondence of `RegularPQ` is a `CaseC` block (derived from `Comm a b`, `not Comm a c`). -/
theorem caseC_of_regular {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2)) :
    ∃ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx := by
  obtain ⟨idx, hA, hcnt⟩ := hreg
  have h1 := idx_dist_of_angle T.C idx hA
  have h3 := notComb_c_of_comm (slen_pos T.C 2) hab hac
  have h2 : ∀ X, cnt T.C idx X 0 = cnt T.C idx X 1 := fun X => hcnt X
  exact ⟨idx, ⟨h1, hA, h2, h3⟩⟩

set_option maxHeartbeats 1600000 in
/-- **Printed Laczkovich Lemma 6.2, clause 1 (alpha != beta: no kites at all)**, in the printed context.
Extra hypothesis (named in the header): `alpha`, `beta` are not right angles. -/
theorem lemma62_alpha_ne_beta_print {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C)
    (h1 : angleAt T.C.model 2 < Real.pi / 2) (h3 : angleAt T.C.model 2 ≠ Real.pi / 3)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2))
    (hP : ∀ j : Fin M, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1)
    (hαβ : angleAt T.C.model 0 ≠ angleAt T.C.model 1)
    (hα : angleAt T.C.model 0 ≠ Real.pi / 2) (hβ : angleAt T.C.model 1 ≠ Real.pi / 2) :
    ∃ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx ∧ ∀ X Y : Plane, ¬ GKite T.C idx X Y := by
  classical
  obtain ⟨idx, hA, hcnt⟩ := hreg
  haveI : HasFansC T.C.toRegionDissection := hasFansC_poly _ T.P T.region_eq
  have h1' := idx_dist_of_angle T.C idx hA
  have h3' := notComb_c_of_comm (slen_pos T.C 2) hab hac
  have h2' : ∀ X, cnt T.C idx X 0 = cnt T.C idx X 1 := fun X => hcnt X
  have hC : CaseC T.C idx := ⟨h1', hA, h2', h3'⟩
  refine ⟨idx, hC, ?_⟩
  have hs := sum_angles T.C
  have hpi := Real.pi_pos
  have hAng : AngGen (fun l => T.C.model.angleAt l) :=
    { pos := fun l => Erdos634.MarchFlank.cornerAngle_pos T.C.model l
      sum := hs
      ne01 := hαβ
      ne02 := fun h => hac (by rw [slen_eq_of_angle02 T.C h]; exact comm_refl' _)
      ne12 := fun h => hac (comm_trans' hab (by rw [slen_eq_of_angle12 T.C h]; exact comm_refl' _))
      r0 := hα
      r1 := hβ
      r2 := h1.ne }
  rcases lemma61_core T.C T.P T.region_eq idx hC h1 h3 with hP' | ⟨-, a, ha1, -, -⟩
  · have hcor := corners_of_cntP0 T.C T.P T.region_eq idx hC h1 hP'
    exact no_gkite_of_angGen T idx hC h1 h3 hab hac hAng hcor
  · exfalso
    have h2 := hP (a + 1)
    have ha1' : T.P.angle (a + 1) = angleAt T.C.model 2 := ha1
    rw [ha1'] at h2
    linarith

/-- every hypothesis of `lemma62_alpha_ne_beta_print` holds on the 204-tile octagon (the paper's type (v) example); the conclusion (no kite pair, `CaseC` available) is obtained. -/
theorem lemma62_ne_witness : ∃ T : PolyTiling 204 8, RegularPQ T.C ∧ angleAt T.C.model 2 < Real.pi / 2 ∧ angleAt T.C.model 2 ≠ Real.pi / 3 ∧
    Comm (slen T.C 0) (slen T.C 1) ∧ ¬ Comm (slen T.C 0) (slen T.C 2) ∧
    (∀ j : Fin 8, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1) ∧
    angleAt T.C.model 0 ≠ angleAt T.C.model 1 ∧ angleAt T.C.model 0 ≠ Real.pi / 2 ∧ angleAt T.C.model 1 ≠ Real.pi / 2 ∧
    ∃ idx : Fin 204 → Equiv.Perm (Fin 3), CaseC T.C idx ∧ ∀ X Y : Plane, ¬ GKite T.C idx X Y := by
  obtain ⟨h1, h3, hab, hac⟩ := Erdos634.Draft.LaczFormal.GenWit.genTiling_excluded4
  obtain ⟨k, -, -, -, hP, -⟩ := Erdos634.Draft.LaczFormal.GenWit.genDiss_concl5
  have G := Erdos634.Draft.LaczFormal.GenWit.genTiling_angGen
  exact ⟨Erdos634.Draft.LaczFormal.GenWit.genTiling, Erdos634.Draft.LaczFormal.GenWit.genTiling_regular, h1, h3, hab, hac, hP,
    G.ne01, G.r0, G.r1,
    lemma62_alpha_ne_beta_print _ Erdos634.Draft.LaczFormal.GenWit.genTiling_regular h1 h3 hab hac hP G.ne01 G.r0 G.r1⟩

end Erdos634.Draft.Wk27L62NoKite

#print axioms Erdos634.Draft.Wk27L62NoKite.no_gkite_of_angGen
#print axioms Erdos634.Draft.Wk27L62NoKite.lemma62_alpha_ne_beta_print
#print axioms Erdos634.Draft.Wk27L62NoKite.lemma62_ne_witness
