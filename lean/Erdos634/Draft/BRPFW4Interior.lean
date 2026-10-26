import Mathlib
import Erdos634.Draft.ThmDRowFrontier
import Erdos634.Draft.BRPFW4WestEdge
import Erdos634.Draft.BRPFW4K2Final
import Erdos634.Draft.BRPFW4Far

/-!
# BRPF W4, session S3: Lemma 33 for an interior start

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
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem FXG_apply' {e f ε : ℝ} (y : Plane) :
    FXG e f ε y = ε * hhG e f * y 0 + (uuG e f - f ^ 2) * y 1 := by
  unfold FXG; rw [lin_apply]

theorem exists_lp_of_FXG (C : CtxBase D e f α β γ L ax ay ε x) {y : Plane}
    (hy : FXG (e : ℝ) (f : ℝ) ε y = lvG (e : ℝ) (f : ℝ) ε x 0) :
    ∃ η : ℝ, y = lpG (e : ℝ) (f : ℝ) ε x 0 η := by
  have S := C.S
  have hε := C.e2
  have hh := hhG_pos S.e0 S.hef'
  set η : ℝ := y 1 / hhG (e : ℝ) (f : ℝ) with hηdef
  refine ⟨η, ?_⟩
  have h1 : y 1 = η * hhG (e : ℝ) (f : ℝ) := by rw [hηdef]; field_simp
  rw [FXG_apply'] at hy
  unfold lvG at hy
  refine plane_ext ?_ ?_
  · simp only [lpG, mkPt_zero]
    have hne : ε * hhG (e : ℝ) (f : ℝ) ≠ 0 := mul_ne_zero (eps_neG hε) hh.ne'
    apply mul_left_cancel₀ hne
    linear_combination hy + ((f : ℝ) ^ 2 - uuG (e : ℝ) (f : ℝ)) * h1
      - (((f : ℝ) ^ 2 - uuG (e : ℝ) (f : ℝ)) * η * hhG (e : ℝ) (f : ℝ)) * hε
  · simp only [lpG, mkPt_one]
    exact h1

theorem PGood_at_ray_intG (C : CtxBase D e f α β γ L ax ay ε x) {w : ℕ} (hw1 : 1 ≤ w) (hwu : w < f)
    (hray : ∀ j : ℕ, j < w → UTG D (e : ℝ) (f : ℝ) ε x 0 (j : ℝ))
    (hch : ∀ j : ℕ, 1 ≤ j → lpG (e : ℝ) (f : ℝ) ε x 0 (j : ℝ) ∈ D.target.carrier →
      openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 0) (lpG (e : ℝ) (f : ℝ) ε x 0 (j : ℝ)) ⊆
        interior D.target.carrier)
    (hT0 : ∃ (ed : Fin N) (k m : Fin 3) (t : ℝ), k ≠ m ∧ (D.tile ed).pts k = lpG (e : ℝ) (f : ℝ) ε x 0 0 ∧ 0 < t ∧
        (D.tile ed).pts m = lpG (e : ℝ) (f : ℝ) ε x 0 t ∧
        (dist ((D.tile ed).pts k) ((D.tile ed).pts m) = ((e : ℝ) * f) ∨
          dist ((D.tile ed).pts k) ((D.tile ed).pts m) = (f : ℝ) ^ 2) ∧
        (∀ i, FXG (e : ℝ) (f : ℝ) ε ((D.tile ed).pts i) ≤ lvG (e : ℝ) (f : ℝ) ε x 0)) :
    lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) ∈ interior D.target.carrier ∧ PGood D (e : ℝ) (f : ℝ) ε x α β (w : ℝ) := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  set P := lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) with hPdef
  have hPmem : P ∈ D.target.carrier := by
    obtain ⟨t, ht⟩ := hray (w - 1) (by omega)
    have := ht.mem₃
    have ed : ((w - 1 : ℕ) : ℝ) + 1 = (w : ℝ) := by rw [Nat.cast_sub hw1]; simp
    rwa [ed] at this
  have hint := hch w hw1 hPmem
  obtain ⟨tE, k, m, hkm, hk, hm, hle, hP⟩ := west_edge_at_rayG C hw1 hwu hray hint hT0
  obtain ⟨j, hjk, hjm⟩ := fin3_third k m hkm
  have hkj : k ≠ j := Ne.symm hjk
  have hmj : m ≠ j := Ne.symm hjm
  have hFP : FXG (e : ℝ) (f : ℝ) ε P = lvG (e : ℝ) (f : ℝ) ε x 0 := FXG_lp hε 0 (w : ℝ)
  -- the third vertex is strictly west
  have hj' : FXG (e : ℝ) (f : ℝ) ε ((D.tile tE).pts j) < FXG (e : ℝ) (f : ℝ) ε P := by
    rw [hFP]
    refine lt_of_le_of_ne (hle j) ?_
    intro heq
    refine two_vertices_on_line (D.tile tE) (FXG (e : ℝ) (f : ℝ) ε) (lvG (e : ℝ) (f : ℝ) ε x 0)
      (FXG_ne hu huv hε) (fun i => ?_)
    rcases fin3_cover k m j hkm hkj hmj i with rfl | rfl | rfl
    · exact hk
    · exact hm
    · exact heq
  have hW : Erdos634.Draft.ThmDRun.WestCover D.toDissection (FXG (e : ℝ) (f : ℝ) ε) P :=
    Erdos634.Draft.ThmDRun.westCover_of_edge (D := D.toDissection) (FXG (e : ℝ) (f : ℝ) ε) tE hkm hkj hmj hP (by rw [hk, hFP])
      (by rw [hm, hFP]) (fun i => by rw [hFP]; exact hle i) hj'
  -- `P` is interior to the target
  obtain ⟨ηA, hA⟩ := exists_lp_of_FXG C hk
  obtain ⟨ηB, hB⟩ := exists_lp_of_FXG C hm
  have hPint : P ∈ interior D.target.carrier := by
    rw [hA, hB, openSegment_eq_image_lineMap] at hP
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hP
    rw [lineMap_lpG] at hs
    have hsw := lpG_eta_eq hu huv hs
    have hAm : lpG (e : ℝ) (f : ℝ) ε x 0 ηA ∈ D.target.carrier := by
      rw [← hA]; exact pts_mem_target D.toDissection tE k
    have hBm : lpG (e : ℝ) (f : ℝ) ε x 0 ηB ∈ D.target.carrier := by
      rw [← hB]; exact pts_mem_target D.toDissection tE m
    have hM : lpG (e : ℝ) (f : ℝ) ε x 0 ((w : ℝ) / 2) ∈ interior D.target.carrier := by
      apply hint
      rw [openSegment_eq_image_lineMap]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [lineMap_lpG]
      refine lpG_congr (by ring) ?_
      ring
    -- the upper endpoint
    have key : ∀ ηU : ℝ, (w : ℝ) < ηU → lpG (e : ℝ) (f : ℝ) ε x 0 ηU ∈ D.target.carrier →
        P ∈ interior D.target.carrier := by
      intro ηU hU hUm
      have hopen := D.target.convex.openSegment_interior_closure_subset_interior hM (subset_closure hUm)
      apply hopen
      rw [openSegment_eq_image_lineMap]
      have hden : 0 < ηU - (w : ℝ) / 2 := by linarith
      refine ⟨((w : ℝ) / 2) / (ηU - (w : ℝ) / 2), ⟨div_pos (by linarith) hden, ?_⟩, ?_⟩
      · rw [div_lt_one hden]; linarith
      · rw [lineMap_lpG, hPdef]
        refine lpG_congr (by ring) ?_
        rw [div_mul_cancel₀ _ hden.ne']; ring
    have hAB : ηA ≠ ηB := by
      intro h; apply hkm; apply (D.tile tE).indep.injective; rw [hA, hB, h]
    by_cases hAw : (w : ℝ) < ηA
    · exact key ηA hAw hAm
    · push_neg at hAw
      by_cases hBw : (w : ℝ) < ηB
      · exact key ηB hBw hBm
      · push_neg at hBw
        exfalso
        rcases lt_or_gt_of_ne hAB with h | h <;> nlinarith
  exact ⟨hPint, PGood_of_westG C (by positivity) hPint hW⟩

theorem lemma33_interiorG (C : CtxBase D e f α β γ L ax ay ε x) {n : ℕ} (hn1 : 1 ≤ n) (hnu : n < f)
    (hrun : ∀ i : ℕ, i < n → UTG D (e : ℝ) (f : ℝ) ε x (i : ℝ) 0)
    (hch : ∀ j : ℕ, 1 ≤ j → lpG (e : ℝ) (f : ℝ) ε x 0 (j : ℝ) ∈ D.target.carrier →
      openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 0) (lpG (e : ℝ) (f : ℝ) ε x 0 (j : ℝ)) ⊆
        interior D.target.carrier)
    (hT0 : ∃ (ed : Fin N) (k m : Fin 3) (t : ℝ), k ≠ m ∧ (D.tile ed).pts k = lpG (e : ℝ) (f : ℝ) ε x 0 0 ∧ 0 < t ∧
        (D.tile ed).pts m = lpG (e : ℝ) (f : ℝ) ε x 0 t ∧
        (dist ((D.tile ed).pts k) ((D.tile ed).pts m) = ((e : ℝ) * f) ∨
          dist ((D.tile ed).pts k) ((D.tile ed).pts m) = (f : ℝ) ^ 2) ∧
        (∀ i, FXG (e : ℝ) (f : ℝ) ε ((D.tile ed).pts i) ≤ lvG (e : ℝ) (f : ℝ) ε x 0))
    (hVnv : (∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) →
      lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∉ Set.range D.target.pts)
    (hnoγ : ∀ (t : Fin N) (k : Fin 3), (D.tile t).pts k ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts k) ≠ γ)
    (hstop : lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∈ Set.range D.target.pts ∨
      ∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) : False := by
  have S := C.S
  have hnv : n < f := hnu
  have hQmem : ∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ D.target.carrier := by
    intro w hw1 hwn
    obtain ⟨t, ht⟩ := hrun (w - 1) (by omega)
    have := ht.mem₂
    have ed : ((w - 1 : ℕ) : ℝ) + 1 = (w : ℝ) := by rw [Nat.cast_sub hw1]; simp
    rwa [ed] at this
  have hQf : ∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier := by
    intro w hw1 hwn
    have h0 : (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) 1 = 0 := by rw [lpG_snd]; ring
    refine Erdos634.Draft.ThmDRun.frontier_of_dir (f := fun q => q 1) D.target.isCompact.isClosed
      (fun y hy => (S.mem hy).1) (hQmem w hw1 hwn) h0 (EuclideanSpace.single 1 (-1)) ?_
    intro s hs
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
    simp [h0, hs]
  refine lemma33_final_gen C hn1 hnv hrun
    (fun w h1 h2 hr => (PGood_at_ray_intG C h1 (by omega) hr hch hT0).2) hQf
    (fun w h1 h2 hr => ?_) hVnv hnoγ hstop
  have hPi := (PGood_at_ray_intG C h1 (by omega) hr hch hT0).1
  exact D.target.convex.openSegment_interior_closure_subset_interior hPi (subset_closure (hQmem w h1 h2))



end Erdos634.Draft.BRPFW4
