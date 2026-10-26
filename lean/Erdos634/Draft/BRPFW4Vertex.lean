import Mathlib
import Erdos634.Draft.BRPFW4Fan
import Erdos634.Draft.BRPFW4Trap
import Erdos634.Draft.SideRunGRow

/-!
# BRPF W4, session S3 (C4 part 5): the far-side fan at an interior diagonal vertex and at a frontier point, for the paper's tile

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Script port of `ThmDRowVertex` (`vertexfan_T` -> `vertexfan_G`) using `farside_fan_vertexB`; `pinfanB_ang` via `PinPlumbing.junction_equation` and `fan_of_cvalB`.
-/

open scoped Classical
open Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.TilePlacement Erdos634.Draft.SideRun Set
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1

variable {N : ℕ} {D : CongruentDissection N}

theorem cross_smul_left' (k : ℝ) (a b : Plane) : cross (k • a) b = k * cross a b := by
  unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- `hasV_mem`: the vertices of a tile named by `HasV` lie in its carrier. -/
theorem hasV_mem {t : Fin N} {A B C : Plane} (h : HasV D t A B C) :
    A ∈ (D.tile t).carrier ∧ B ∈ (D.tile t).carrier ∧ C ∈ (D.tile t).carrier := by
  obtain ⟨k, m, j, -, -, -, hk, hm, hj⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  · rw [← hm]; exact subset_convexHull ℝ _ ⟨m, rfl⟩
  · rw [← hj]; exact subset_convexHull ℝ _ ⟨j, rfl⟩

/-- Alternative cover hypothesis: the two near tiles may be assigned to the two sides in either order. -/
theorem hcov_of_segments_or {N : ℕ} (D : Dissection N) (p u : Plane) (hu : u ≠ 0) {r0 : ℝ}
    (hr0 : r0 ≤ ‖u‖) (t1 t2 : Fin N)
    (hp1 : p ∈ (D.tile t1).carrier) (hp2 : p ∈ (D.tile t2).carrier)
    (h1 : p + u ∈ (D.tile t1).carrier ∧ p - u ∈ (D.tile t2).carrier ∨
          p + u ∈ (D.tile t2).carrier ∧ p - u ∈ (D.tile t1).carrier)
    (hR1 : (D.tile t1).carrier ⊆ RightHP p u) (hR2 : (D.tile t2).carrier ⊆ RightHP p u) :
    ∀ c : Plane, cross u (c - p) = 0 → c ∈ ball p r0 →
      ∃ j, c ∈ (D.tile j).carrier ∧ (D.tile j).carrier ⊆ RightHP p u := by
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
  · exact hcov_of_segments D p u hu hr0 t1 t2 hp1 a hp2 b hR1 hR2
  · exact hcov_of_segments D p u hu hr0 t2 t1 hp2 a hp1 b hR2 hR1

section lat

variable {e f : ℕ} {α β γ L ax ay ε x : ℝ}

/-- the direction vector of an `a`-edge, oriented from the lower to the upper end -/
noncomputable def dvecG (e f ε x ξ η : ℝ) : Plane := lpG e f ε x ξ (η + 1) - lpG e f ε x (ξ + 1) η

theorem leftHP_iff_GSG (hε : ε ^ 2 = 1) (ξ η : ℝ) (p y : Plane) :
    y ∈ LeftHP p ((-ε) • dvecG e f ε x ξ η) ↔ GSG e f ε y ≤ GSG e f ε p := by
  unfold LeftHP dvecG
  simp only [mem_setOf_eq]
  rw [cross_smul_left', cross_mG hε, map_sub]
  constructor
  · intro h; nlinarith [hε]
  · intro h; nlinarith [hε]

theorem rightHP_iff_GSG (hε : ε ^ 2 = 1) (ξ η : ℝ) (p y : Plane) :
    y ∈ RightHP p ((-ε) • dvecG e f ε x ξ η) ↔ GSG e f ε p ≤ GSG e f ε y := by
  unfold RightHP dvecG
  simp only [mem_setOf_eq]
  rw [cross_smul_left', cross_mG hε, map_sub]
  constructor
  · intro h; nlinarith [hε]
  · intro h; nlinarith [hε]

theorem dvecG_ne (S : SetupG D e f α β γ L ax ay) {ξ η : ℝ} : dvecG (e : ℝ) (f : ℝ) ε x ξ η ≠ 0 := by
  unfold dvecG
  refine sub_ne_zero.mpr (lpG_ne_eta S.e0 S.hef' ?_)
  linarith

theorem lp_minus_d {ε x : ℝ} (ξ η : ℝ) :
    lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η - dvecG (e : ℝ) (f : ℝ) ε x ξ η
      = lpG (e : ℝ) (f : ℝ) ε x (ξ + 2) (η - 1) := by
  have h := lp_extG (e : ℝ) (f : ℝ) ε x (ξ + 1) η ξ (η + 1) 1
  have ed : lpG (e : ℝ) (f : ℝ) ε x (ξ + 1 + 1 * (ξ + 1 - ξ)) (η + 1 * (η - (η + 1)))
      = lpG (e : ℝ) (f : ℝ) ε x (ξ + 2) (η - 1) := lpG_congr (by ring) (by ring)
  rw [ed] at h
  rw [← h]; unfold dvecG; rw [one_smul]; abel

theorem lp_plus_d {ε x : ℝ} (ξ η : ℝ) :
    lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η + dvecG (e : ℝ) (f : ℝ) ε x ξ η
      = lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1) := by
  unfold dvecG; abel

theorem carrier_sub_right {t : Fin N} {A B C : Plane} (hε : ε ^ 2 = 1) (h : HasV D t A B C) (ξ η : ℝ) (p : Plane)
    (hA : GSG (e : ℝ) (f : ℝ) ε p ≤ GSG (e : ℝ) (f : ℝ) ε A)
    (hB : GSG (e : ℝ) (f : ℝ) ε p ≤ GSG (e : ℝ) (f : ℝ) ε B)
    (hC : GSG (e : ℝ) (f : ℝ) ε p ≤ GSG (e : ℝ) (f : ℝ) ε C) :
    (D.tile t).carrier ⊆ RightHP p ((-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η) := by
  refine carrier_subset_of_pts (convex_rightHP _ _) _ (fun j => ?_)
  rw [rightHP_iff_GSG hε ξ η p]
  exact h.all (P := fun y => GSG (e : ℝ) (f : ℝ) ε p ≤ GSG (e : ℝ) (f : ℝ) ε y) hA hB hC j

theorem carrier_sub_left {t : Fin N} (hε : ε ^ 2 = 1) (ξ η : ℝ) (p : Plane)
    (h : ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ GSG (e : ℝ) (f : ℝ) ε p) :
    (D.tile t).carrier ⊆ LeftHP p ((-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η) := by
  refine carrier_subset_of_pts (convex_leftHP _ _) _ (fun j => ?_)
  rw [leftHP_iff_GSG hε ξ η p]
  exact h j

/-- **The far-side fan at an interior diagonal vertex.** -/
theorem vertexfan_G (C : CtxBase D e f α β γ L ax ay ε x) {ξ η : ℝ}
    (hint : lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η ∈ interior D.target.carrier)
    {n1 n2 tW tE : Fin N}
    (hn1 : HasV D n1 (lpG (e : ℝ) (f : ℝ) ε x ξ η) (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
      (lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1)))
    (hn2 : HasV D n2 (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x (ξ + 2) (η - 1))
      (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η))
    (hWL : ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile tW).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (ξ + η + 1))
    (hEL : ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile tE).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (ξ + η + 1))
    (hWE : tW ≠ tE) (a a' : Ang)
    (hWa : (D.tile tW).localAngle (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) = angValB α β a)
    (hEa : (D.tile tE).localAngle (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) = angValB α β a') :
    ∃ m : Cnt, FanB (Cnt.add (Cnt.add a.cnt a'.cnt) m) := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hGp : GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
      = -lvG (e : ℝ) (f : ℝ) ε x (ξ + η + 1) := by
    rw [GSG_lp hε]; congr 2; ring
  have hd0 : dvecG (e : ℝ) (f : ℝ) ε x ξ η ≠ 0 := dvecG_ne S
  have hw0 : (-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η ≠ 0 :=
    smul_ne_zero (neg_ne_zero.mpr (eps_neG hε)) hd0
  have hwn : 0 < ‖(-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η‖ := norm_pos_iff.mpr hw0
  have i11 : GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
      ≤ GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x ξ η) := by
    rw [hGp, GSG_lp hε]
    have := lvG_le (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (s := ξ + η) (s' := ξ + η + 1)
      hu huv (by linarith)
    linarith
  have i13 : GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
      ≤ GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1)) := by
    rw [hGp, GSG_lp hε]
    have ed : ξ + (η + 1) = ξ + η + 1 := by ring
    rw [ed]
  have i21 : GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
      ≤ GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) (η - 1)) := by
    rw [hGp, GSG_lp hε]
    have := lvG_le (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (s := ξ + 1 + (η - 1)) (s' := ξ + η + 1)
      hu huv (by linarith)
    linarith
  have i22 : GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
      ≤ GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x (ξ + 2) (η - 1)) := by
    rw [hGp, GSG_lp hε]
    have := lvG_le (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (s := ξ + 2 + (η - 1)) (s' := ξ + η + 1)
      hu huv (by linarith)
    linarith
  have hR1 := carrier_sub_right (e := e) (f := f) (x := x) hε hn1 ξ η
    (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) i11 le_rfl i13
  have hR2 := carrier_sub_right (e := e) (f := f) (x := x) hε hn2 ξ η
    (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) i21 i22 le_rfl
  -- the ball
  obtain ⟨t, htsub, htopen, hpt⟩ := mem_interior.mp hint
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp htopen _ hpt
  have hr0 : 0 < min r ‖(-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η‖ := lt_min hr hwn
  have hball : ball (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) (min r ‖(-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η‖)
      ⊆ D.target.carrier := (ball_subset_ball (min_le_left _ _)).trans (hrsub.trans htsub)
  -- covering
  have hmem1 := hasV_mem hn1
  have hmem2 := hasV_mem hn2
  have hpd := lp_plus_d (e := e) (f := f) (ε := ε) (x := x) ξ η
  have hmd := lp_minus_d (e := e) (f := f) (ε := ε) (x := x) ξ η
  have hcov := hcov_of_segments_or D.toDissection (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
    ((-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η) hw0 (r0 := min r ‖(-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η‖) (min_le_right _ _) n1 n2 hmem1.2.1 hmem2.2.2
    (by
      rcases C.hε with h | h
      · right
        have hw' : (-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η = -dvecG (e : ℝ) (f : ℝ) ε x ξ η := by
          rw [h]; simp
        refine ⟨?_, ?_⟩
        · rw [hw', ← sub_eq_add_neg, hmd]; exact hmem2.2.1
        · rw [hw', sub_neg_eq_add, hpd]; exact hmem1.2.2
      · left
        have hw' : (-ε) • dvecG (e : ℝ) (f : ℝ) ε x ξ η = dvecG (e : ℝ) (f : ℝ) ε x ξ η := by
          rw [h]; simp
        refine ⟨?_, ?_⟩
        · rw [hw', hpd]; exact hmem1.2.2
        · rw [hw', hmd]; exact hmem2.2.1)
    hR1 hR2
  have hWL' := carrier_sub_left (e := e) (f := f) (x := x) (t := tW) hε ξ η (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
    (fun j => by rw [hGp]; exact hWL j)
  have hEL' := carrier_sub_left (e := e) (f := f) (x := x) (t := tE) hε ξ η (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
    (fun j => by rw [hGp]; exact hEL j)
  exact farside_fan_vertexB D.toDissection D.model (fun i => (D.tiles_congruent i).symm) S.hA.hrel S.hA.hirr S.hA.hα S.hA.hβ
    S.hM.hα' S.hM.hβ' (S.hM.hγ'.trans S.hA.hγdef) _ _ hw0 hr0 hball hcov tW tE hWE hWL' hEL' a a' hWa hEa

end lat

/-- **Fan at a frontier non-vertex**, for the paper's tile, in terms of `Ang` -/
theorem pinfanB_ang {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (h3 : 3 * α + 2 * β = Real.pi)
    (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hA0 : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hA1 : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hA2 : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = 2 * α + β) {p : Plane}
    (hp : p ∈ frontier D.target.carrier) (hv : p ∉ Set.range D.target.pts)
    (tW tE : Fin N) (hWE : tW ≠ tE) (a a' : Ang)
    (hW : (D.tile tW).localAngle p = angValB α β a) (hE : (D.tile tE).localAngle p = angValB α β a') :
    ∃ m : Cnt, FanB (Cnt.add (Cnt.add a.cnt a'.cnt) m) := by
  have hpos : ∀ b : Ang, 0 < angValB α β b := by
    intro b; cases b <;> simp only [angValB] <;> linarith
  obtain ⟨x, y, z, hxyz⟩ := Erdos634.PinPlumbing.junction_equation D.toDissection D.model (fun i => (D.tiles_congruent i).symm)
    hp hv tW tE hWE (by rw [hW]; exact hpos _) (by rw [hE]; exact hpos _)
  rw [hA0, hA1, hA2, hW, hE] at hxyz
  refine ⟨(x, y, z), fan_of_cvalB h3 H1 _ ?_⟩
  rw [cvalB_add, cvalB_add, cvalB_ang, cvalB_ang]
  simp only [cvalB]
  linarith

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.vertexfan_G
#print axioms Erdos634.Draft.BRPFW4.pinfanB_ang
