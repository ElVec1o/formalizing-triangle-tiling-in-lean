import Mathlib
import Erdos634.Draft.BRPFW4Step33b
import Erdos634.Draft.BRPFW4Orient2

/-!
# BRPF W4, session S3: column orientation (col_orient), vertex angles, the north tile of Lemma 32

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Script port of `_tmp.lean` (gamma = 2alpha tile) to the paper's tile (lattice `lpG`, frame `CtxBase`, fan layer `BRPFW4Fan`).
-/

open scoped Classical
open Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.TilePlacement Erdos634.Draft.SideRun Set
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmDRowFar

theorem lpG_shift (e f ε x a ξ η : ℝ) :
    lpG e f ε x ξ η = lpG e f ε (x + ε * a * f ^ 2) (ξ - a) η := by
  unfold lpG
  exact mkPt_congr (by ring) rfl

theorem lvG_shift {e f ε x : ℝ} (hε : ε ^ 2 = 1) (a r : ℝ) :
    lvG e f ε (x + ε * a * f ^ 2) r = lvG e f ε x (a + r) := by
  unfold lvG
  linear_combination (hhG e f * a * f ^ 2) * hε

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem col_orient' (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ) (hw0 : 0 < w) (hwv : w < f)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)))
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
      interior D.target.carrier)
    {P' Q' : Plane}
    (hfP' : GSG (e : ℝ) (f : ℝ) ε P' = -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ))
    (hfQ' : GSG (e : ℝ) (f : ℝ) ε Q' = -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ))
    (hP'm : lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) ∈ openSegment ℝ P' (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0))
    (hQ'm : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) Q')
    (hclP : ∀ ed ∈ D.toDissection.lineChain (GSG (e : ℝ) (f : ℝ) ε) (-lvG (e : ℝ) (f : ℝ) ε x (w : ℝ)),
      ¬ Straddles ((D.tile ed.1).edge ed.2) P' (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0))
    (hclQ : ∀ ed ∈ D.toDissection.lineChain (GSG (e : ℝ) (f : ℝ) ε) (-lvG (e : ℝ) (f : ℝ) ε x (w : ℝ)),
      ¬ Straddles ((D.tile ed.1).edge ed.2) Q' (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)))
    (hbase : 0 < w → ∀ (t : Fin N) (k m : Fin 3), k ≠ m →
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (((0 : ℕ) : ℝ) + 1) (ηw w 0) →
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) →
      (∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ)) →
      (D.tile t).localAngle (lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1)) = β) :
    ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i + 1)) := by
  have S := C.S
  have hε := C.e2
  have hfar := hfar_of_near_run C w hw0 hwv hnear hint hfP' hfQ' hP'm hQ'm hclP hclQ
  have hint' : ∀ i : ℕ, i + 1 < w → lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∈ interior D.target.carrier := by
    intro i hi
    have hiR : (i : ℝ) + 1 < w := by exact_mod_cast hi
    have hηpos : 0 < ηw w i := by unfold ηw; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have hηlt : ηw w i < w := by unfold ηw; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have := diag_vertex_interior S hε hw0 hηpos hηlt hint
    rwa [show (w : ℝ) - ηw w i = (i : ℝ) + 1 by unfold ηw; ring] at this
  exact row_orient_base C w hnear hfar hint' hbase



theorem vertex_angle_ne_zero (S : SetupG D e f α β γ L ax ay) (i : Fin N) (k : Fin 3) :
    (D.tile i).localAngle ((D.tile i).pts k) ≠ 0 := by
  have hβpos : 0 < β := by
    have h := Erdos634.MarchFlank.cornerAngle_pos D.model 1
    have e' : cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = β := S.hM.hβ'
    rw [e'] at h; exact h
  have hγpos : 0 < γ := by rw [S.hA.hγdef]; linarith [S.hA.hα]
  obtain ⟨m, hkm⟩ : ∃ m : Fin 3, k ≠ m := ⟨k + 1, (fin3_succ_ne k).2.1.symm⟩
  obtain ⟨j₃, hjk, hjm⟩ := fin3_third k m hkm
  have hang := angle_at_vertexG D S.tile S.hM i hkm (Ne.symm hjk) (Ne.symm hjm)
  rcases vertex_dist_casesG D S.hM i (Ne.symm hjm) with h | h | h
  · rw [hang.1 h]; exact S.hA.hα.ne'
  · rw [hang.2.1 h]; exact hβpos.ne'
  · rw [hang.2.2 h]; exact hγpos.ne'

/-- **The north tile `T_N` of Lemma 32.** -/
theorem tN_facts (C : CtxBase D e f α β γ L ax ay ε x) {r m0 : ℕ} (hr : 1 ≤ r) {tN : Fin N} {kN mN : Fin 3}
    (hkm : kN ≠ mN)
    (hk : GHG (f : ℝ) ((D.tile tN).pts kN) = -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * (r : ℝ)))
    (hm : GHG (f : ℝ) ((D.tile tN).pts mN) = -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * (r : ℝ)))
    (hle : ∀ i, GHG (f : ℝ) ((D.tile tN).pts i) ≤ -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * (r : ℝ)))
    (hR : lpG (e : ℝ) (f : ℝ) ε x (m0 : ℝ) (r : ℝ) ∈ openSegment ℝ ((D.tile tN).pts kN) ((D.tile tN).pts mN)) :
    (D.tile tN).localAngle (lpG (e : ℝ) (f : ℝ) ε x (m0 : ℝ) (r : ℝ)) = Real.pi ∧
    (∃ θ : ℝ, 0 < θ ∧ ∀ y ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x ((m0 : ℝ) - θ) ((r : ℝ) + θ))
        (lpG (e : ℝ) (f : ℝ) ε x (m0 : ℝ) (r : ℝ)), y ∈ interior (D.tile tN).carrier) ∧
    (∃ iw ie : Fin 3, ∃ δ : ℝ, 0 < δ ∧
      -lvG (e : ℝ) (f : ℝ) ε x ((m0 : ℝ) + r) < GSG (e : ℝ) (f : ℝ) ε ((D.tile tN).pts iw) ∧
      (D.tile tN).pts ie = lpG (e : ℝ) (f : ℝ) ε x ((m0 : ℝ) + δ) (r : ℝ)) := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hF : GHG (f : ℝ) ≠ 0 := GHG_ne hu huv
  have hnh := nhG_pos hu huv
  obtain ⟨-, hpi, hpush⟩ := edge_interior_push (D.tile tN) hkm (GHG (f : ℝ)) hF _ hk hm hle hR
  refine ⟨hpi, ?_, ?_⟩
  · -- the push direction `d = lp (m0-1) (r+1) - R`
    set R := lpG (e : ℝ) (f : ℝ) ε x (m0 : ℝ) (r : ℝ) with hRdef
    set d : Plane := lpG (e : ℝ) (f : ℝ) ε x ((m0 : ℝ) - 1) ((r : ℝ) + 1) - R with hd
    have hGd : GHG (f : ℝ) d < 0 := by
      rw [hd, map_sub, GHG_lp, hRdef, GHG_lp]
      nlinarith
    obtain ⟨ε0, hε0, hpush'⟩ := hpush d hGd
    refine ⟨ε0 / 2, by positivity, fun y hy => ?_⟩
    rw [openSegment_eq_image_lineMap] at hy
    obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hy
    have ed : AffineMap.lineMap (lpG (e : ℝ) (f : ℝ) ε x ((m0 : ℝ) - ε0 / 2) ((r : ℝ) + ε0 / 2)) R τ
        = R + ((1 - τ) * (ε0 / 2)) • d := by
      rw [AffineMap.lineMap_apply]
      have hext : lpG (e : ℝ) (f : ℝ) ε x ((m0 : ℝ) - ε0 / 2) ((r : ℝ) + ε0 / 2) = R + (ε0 / 2) • d := by
        rw [hd, hRdef]
        have := lp_extG (e := (e : ℝ)) (f := (f : ℝ)) ε x (m0 : ℝ) (r : ℝ) ((m0 : ℝ) - 1) ((r : ℝ) + 1) (-(ε0 / 2))
        rw [show (m0 : ℝ) + -(ε0 / 2) * ((m0 : ℝ) - ((m0 : ℝ) - 1)) = (m0 : ℝ) - ε0 / 2 by ring,
          show (r : ℝ) + -(ε0 / 2) * ((r : ℝ) - ((r : ℝ) + 1)) = (r : ℝ) + ε0 / 2 by ring] at this
        rw [← this]
        module
      rw [hext]
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      module
    rw [ed]
    exact hpush' _ (by nlinarith) (by nlinarith)
  · -- a vertex of `T_N` west of the diagonal
    set p := (D.tile tN).pts kN with hp
    set q := (D.tile tN).pts mN with hq
    have ep := onRow_eq_lp (x := x) (η := (r : ℝ)) hu huv hε hk
    have eq' := onRow_eq_lp (x := x) (η := (r : ℝ)) hu huv hε hm
    set ξp := xiOf (e : ℝ) (f : ℝ) ε x (r : ℝ) p with hξp
    set ξq := xiOf (e : ℝ) (f : ℝ) ε x (r : ℝ) q with hξq
    have hpq : p ≠ q := fun h => hkm ((D.tile tN).indep.injective h)
    have hξne : ξp ≠ ξq := by
      intro h; apply hpq; rw [ep, eq', h]
    have hR' := hR
    rw [ep, eq'] at hR'
    obtain ⟨t, h1, h2, ht⟩ := row_seg_param (openSegment_subset_segment ℝ _ _ hR')
    have htm : t = (m0 : ℝ) := lpG_xi_eq hu huv hε ht.symm
    rw [htm] at h1 h2
    have hm0p : (m0 : ℝ) ≠ ξp := by
      intro h
      have : lpG (e : ℝ) (f : ℝ) ε x (m0 : ℝ) (r : ℝ) = p := by rw [h, ← ep]
      rw [this] at hR
      exact hpq (left_mem_openSegment_iff.mp hR)
    have hm0q : (m0 : ℝ) ≠ ξq := by
      intro h
      have : lpG (e : ℝ) (f : ℝ) ε x (m0 : ℝ) (r : ℝ) = q := by rw [h, ← eq']
      rw [this] at hR
      exact hpq (right_mem_openSegment_iff.mp hR)
    rcases lt_or_gt_of_ne hξne with hlt | hgt
    · rw [min_eq_left hlt.le] at h1
      rw [max_eq_right hlt.le] at h2
      have hξ : ξp < m0 := lt_of_le_of_ne h1 (Ne.symm hm0p)
      have hξ' : (m0 : ℝ) < ξq := lt_of_le_of_ne h2 hm0q
      refine ⟨kN, mN, ξq - m0, by linarith, ?_, ?_⟩
      · rw [← hp, ep, GSG_lp hε]
        refine neg_lt_neg (lvG_lt hu huv ?_)
        linarith
      · rw [← hq, eq']
        exact lpG_congr (by ring) rfl
    · rw [min_eq_right hgt.le] at h1
      rw [max_eq_left hgt.le] at h2
      have hξ : ξq < m0 := lt_of_le_of_ne h1 (Ne.symm hm0q)
      have hξ' : (m0 : ℝ) < ξp := lt_of_le_of_ne h2 hm0p
      refine ⟨mN, kN, ξp - m0, by linarith, ?_, ?_⟩
      · rw [← hq, eq', GSG_lp hε]
        refine neg_lt_neg (lvG_lt hu huv ?_)
        linarith
      · rw [← hp, ep]
        exact lpG_congr (by ring) rfl


end Erdos634.Draft.BRPFW4
