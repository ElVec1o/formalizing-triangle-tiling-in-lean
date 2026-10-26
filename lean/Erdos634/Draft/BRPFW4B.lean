import Mathlib
import Erdos634.Draft.BRPFW4Col
import Erdos634.Draft.BRPFW4A2

/-!
# BRPF W4, session S3: Lemma 32, step B: the east chain of sigma is the column of nabla tiles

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
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmDRowFar Erdos634.Draft.ThmDRun

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem L32_BG (C : CtxBase D e f α β γ L ax ay ε x) {n s r : ℕ} (hnv : n < f) (hr : 1 ≤ r) (hrs : r < s)
    (hsn : s ≤ n) (Tt : TrapG D (e : ℝ) (f : ℝ) ε x s r)
    (hN : ∃ (tN : Fin N) (kN mN : Fin 3), kN ≠ mN ∧
      GHG (f : ℝ) ((D.tile tN).pts kN) = -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * (r : ℝ)) ∧
      GHG (f : ℝ) ((D.tile tN).pts mN) = -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * (r : ℝ)) ∧
      (∀ i, GHG (f : ℝ) ((D.tile tN).pts i) ≤ -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * (r : ℝ))) ∧
      lpG (e : ℝ) (f : ℝ) ε x (((s - r : ℕ) : ℝ)) (r : ℝ) ∈
        openSegment ℝ ((D.tile tN).pts kN) ((D.tile tN).pts mN)) :
    (∀ j : ℕ, j < r → DTG D (e : ℝ) (f : ℝ) ε x ((s - 1 - j : ℕ) : ℝ) (j : ℝ)) ∧
    openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x (((s - r : ℕ) : ℝ)) (r : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (s : ℝ) 0) ⊆
      interior D.target.carrier := by
  obtain ⟨tN, kN, mN, hkm, hk, hm, hle, hR⟩ := hN
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  set a : ℕ := s - r with ha
  have ha1 : 1 ≤ a := by omega
  have haR : ((a : ℕ) : ℝ) + (r : ℝ) = (s : ℝ) := by
    rw [ha, Nat.cast_sub hrs.le]; ring
  have hη0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨hπ, ⟨θ, hθ, hext⟩, ⟨iw, ie, δe, hδe, hiw, hie⟩⟩ := tN_facts C (m0 := a) hr hkm hk hm hle hR
  set x' : ℝ := x + ε * (a : ℝ) * ((f : ℝ) ^ 2) with hx'
  have C' : CtxBase D e f α β γ L ax ay ε x' := ⟨C.S, C.hε⟩
  have hsh : ∀ ξ η : ℝ, lpG (e : ℝ) (f : ℝ) ε x' ξ η = lpG (e : ℝ) (f : ℝ) ε x (ξ + (a : ℝ)) η := by
    intro ξ η
    rw [hx', lpG_shift (e : ℝ) (f : ℝ) ε x (a : ℝ) (ξ + (a : ℝ)) η]
    exact lpG_congr (by ring) rfl
  have hlv : lvG (e : ℝ) (f : ℝ) ε x' (r : ℝ) = lvG (e : ℝ) (f : ℝ) ε x (s : ℝ) := by
    rw [hx', lvG_shift hε, haR]
  -- unprimed points
  have hRq : lpG (e : ℝ) (f : ℝ) ε x' 0 (r : ℝ) = lpG (e : ℝ) (f : ℝ) ε x ((a : ℝ)) (r : ℝ) := by
    rw [hsh]; exact lpG_congr (by ring) rfl
  have hQq : lpG (e : ℝ) (f : ℝ) ε x' (r : ℝ) 0 = lpG (e : ℝ) (f : ℝ) ε x (s : ℝ) 0 := by
    rw [hsh]; exact lpG_congr (by rw [← haR]; ring) rfl
  -- near towers
  have hnear' : ∀ i : ℕ, i < r → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x' (i : ℝ) (ηw r i))
      (lpG (e : ℝ) (f : ℝ) ε x' ((i : ℝ) + 1) (ηw r i)) (lpG (e : ℝ) (f : ℝ) ε x' (i : ℝ) (ηw r i + 1)) := by
    intro i hi
    obtain ⟨t, ht⟩ := Tt.1 (i + a) (r - 1 - i) (by omega) (by omega)
    have hj : ((r - 1 - i : ℕ) : ℝ) = ηw r i := by
      unfold ηw; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have hi' : ((i + a : ℕ) : ℝ) = (i : ℝ) + a := by push_cast; ring
    refine ⟨t, hasV_congr ht ?_ ?_ ?_⟩
    · rw [hsh, hi', hj]
    · rw [hsh, hi', hj]; exact lpG_congr (by ring) rfl
    · rw [hsh, hi', hj]
  -- memberships in the target
  have hRmem : lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ) ∈ D.target.carrier := by
    obtain ⟨t, ht⟩ := Tt.2 (a - 1) (r - 1) (by omega) (by omega)
    have := ht.mem₃
    have ed1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by rw [Nat.cast_sub ha1]; simp
    have ed2 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by rw [Nat.cast_sub hr]; simp
    rwa [ed1, ed2] at this
  have hqmem : lpG (e : ℝ) (f : ℝ) ε x (s : ℝ) 0 ∈ D.target.carrier := by
    obtain ⟨t, ht⟩ := Tt.1 (s - 1) 0 (by omega) (by omega)
    have := ht.mem₂
    have ed1 : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
    rw [Nat.cast_zero] at this
    rwa [ed1] at this
  have hq1mem : lpG (e : ℝ) (f : ℝ) ε x ((s : ℝ) - 1) 0 ∈ D.target.carrier := by
    obtain ⟨t, ht⟩ := Tt.1 (s - 1) 0 (by omega) (by omega)
    have := ht.mem₁
    have ed1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    simpa [ed1] using this
  have hEmem : lpG (e : ℝ) (f : ℝ) ε x ((a : ℝ) + δe) (r : ℝ) ∈ D.target.carrier := by
    rw [← hie]; exact pts_mem_target D.toDissection tN ie
  have hint' : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x' 0 (r : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x' (r : ℝ) 0) ⊆
      interior D.target.carrier := by
    rw [hRq, hQq]
    exact C.seg_intG hRmem hqmem (Or.inl hη0) (Or.inl ⟨δe, hδe, hEmem⟩)
      (Or.inr ⟨1, one_pos, hq1mem⟩)
  -- the extension points
  have hθr : (0 : ℝ) < (r : ℝ) + θ := by linarith
  set P'e := lpG (e : ℝ) (f : ℝ) ε x ((a : ℝ) - θ) ((r : ℝ) + θ) with hP'e
  set Q'e := lpG (e : ℝ) (f : ℝ) ε x ((s : ℝ) + 1) (-1) with hQ'e
  have hfP' : GSG (e : ℝ) (f : ℝ) ε P'e = -lvG (e : ℝ) (f : ℝ) ε x' (r : ℝ) := by
    rw [hP'e, GSG_lp hε, hlv, show ((a : ℝ) - θ) + ((r : ℝ) + θ) = (s : ℝ) by rw [← haR]; ring]
  have hfQ' : GSG (e : ℝ) (f : ℝ) ε Q'e = -lvG (e : ℝ) (f : ℝ) ε x' (r : ℝ) := by
    rw [hQ'e, GSG_lp hε, hlv, show ((s : ℝ) + 1) + (-1) = (s : ℝ) by ring]
  have hP'm : lpG (e : ℝ) (f : ℝ) ε x' 0 (r : ℝ) ∈ openSegment ℝ P'e (lpG (e : ℝ) (f : ℝ) ε x' (r : ℝ) 0) := by
    rw [hRq, hQq, openSegment_eq_image_lineMap]
    refine ⟨θ / ((r : ℝ) + θ), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one hθr]; linarith
    · rw [hP'e, lineMap_lpG]
      refine lpG_congr ?_ ?_
      · rw [← haR]; field_simp; ring
      · field_simp; ring
  have hQ'm : lpG (e : ℝ) (f : ℝ) ε x' (r : ℝ) 0 ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x' 0 (r : ℝ)) Q'e := by
    rw [hRq, hQq, openSegment_eq_image_lineMap]
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    refine ⟨(r : ℝ) / ((r : ℝ) + 1), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one hr1]; linarith
    · rw [hQ'e, lineMap_lpG]
      refine lpG_congr ?_ ?_
      · rw [← haR]; field_simp; ring
      · field_simp; ring
  have hclP : ∀ ed ∈ D.toDissection.lineChain (GSG (e : ℝ) (f : ℝ) ε) (-lvG (e : ℝ) (f : ℝ) ε x' (r : ℝ)),
      ¬ Straddles ((D.tile ed.1).edge ed.2) P'e (lpG (e : ℝ) (f : ℝ) ε x' 0 (r : ℝ))
        (lpG (e : ℝ) (f : ℝ) ε x' (r : ℝ) 0) := by
    intro ed _
    rw [hRq]
    exact not_straddles_of_interior D.toDissection (j := tN) (fun y hy => hext y hy) ed.1 ed.2
  have hclQ : ∀ ed ∈ D.toDissection.lineChain (GSG (e : ℝ) (f : ℝ) ε) (-lvG (e : ℝ) (f : ℝ) ε x' (r : ℝ)),
      ¬ Straddles ((D.tile ed.1).edge ed.2) Q'e (lpG (e : ℝ) (f : ℝ) ε x' (r : ℝ) 0)
        (lpG (e : ℝ) (f : ℝ) ε x' 0 (r : ℝ)) := by
    intro ed _
    have hout : ∀ y ∈ openSegment ℝ Q'e (lpG (e : ℝ) (f : ℝ) ε x' (r : ℝ) 0), y ∉ D.target.carrier := by
      intro y hy hmem
      rw [hQq, hQ'e, openSegment_eq_image_lineMap] at hy
      obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hy
      rw [lineMap_lpG] at hmem
      have := (S.mem hmem).1
      rw [lpG_snd] at this
      have hh := hhG_pos S.e0 S.hef'
      have : (-1 + τ * (0 - -1)) * hhG (e : ℝ) (f : ℝ) < 0 := by nlinarith
      linarith [(S.mem hmem).1, lpG_snd (e := (e : ℝ)) (f := (f : ℝ)) ε x ((s : ℝ) + 1 + τ * ((s : ℝ) - ((s : ℝ) + 1))) (-1 + τ * (0 - -1))]
    exact not_straddles_of_outside D.toDissection hout ed.1 ed.2
  -- the three tiles around `R` and the base angle `β`
  obtain ⟨tV, htV⟩ := Tt.2 (a - 1) (r - 1) (by omega) (by omega)
  obtain ⟨tU, htU⟩ := Tt.1 a (r - 1) (by omega) (by omega)
  have ed1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha1]; simp
  have ed2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr]; simp
  have htV' : HasV D tV (lpG (e : ℝ) (f : ℝ) ε x (((a - 1 : ℕ) : ℝ) + 1) ((r - 1 : ℕ) : ℝ))
      (lpG (e : ℝ) (f : ℝ) ε x ((a - 1 : ℕ) : ℝ) (((r - 1 : ℕ) : ℝ) + 1))
      (lpG (e : ℝ) (f : ℝ) ε x (((a - 1 : ℕ) : ℝ) + 1) (((r - 1 : ℕ) : ℝ) + 1)) := htV
  have aV : (D.tile tV).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) = α := by
    have := (D_anglesG S hε htV').2.2
    rwa [show lpG (e : ℝ) (f : ℝ) ε x (((a - 1 : ℕ) : ℝ) + 1) (((r - 1 : ℕ) : ℝ) + 1)
      = lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ) from lpG_congr (by rw [ed1]; ring) (by rw [ed2]; ring)] at this
  have aU : (D.tile tU).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) = γ := by
    have := (U_anglesG S hε htU).2.2
    rwa [show lpG (e : ℝ) (f : ℝ) ε x ((a : ℕ) : ℝ) (((r - 1 : ℕ) : ℝ) + 1) = lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)
      from lpG_congr rfl (by rw [ed2]; ring)] at this
  have hπα : (D.tile tN).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) ≠
      (D.tile tV).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) := by
    rw [hπ, aV]; intro h; linarith [S.hA.hα, S.hA.hβ, S.hA.hrel]
  have hπγ : (D.tile tN).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) ≠
      (D.tile tU).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) := by
    rw [hπ, aU, S.hA.hγdef]; intro h; linarith [S.hA.hα, S.hA.hβ, S.hA.hrel]
  have hαγ : (D.tile tV).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) ≠
      (D.tile tU).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) := by
    rw [aV, aU, S.hA.hγdef]; intro h; linarith [S.hA.hα, S.hA.hβ]
  have n1 : tN ≠ tV := ne_of_angle hπα
  have n2 : tN ≠ tU := ne_of_angle hπγ
  have n3 : tV ≠ tU := ne_of_angle hαγ
  have hsum3 : ∑ i ∈ ({tN, tV, tU} : Finset (Fin N)), (D.tile i).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ))
      = 2 * Real.pi - β := by
    rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]), Finset.sum_singleton, hπ, aV, aU,
      S.hA.hγdef]
    have := S.hA.hrel
    linarith
  have hRint : lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ) ∈ interior D.target.carrier := by
    apply Erdos634.Draft.E60Second.interior_of_sum_gt_pi D.toDissection
    have hle3 : ∑ i ∈ ({tN, tV, tU} : Finset (Fin N)), (D.tile i).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ))
        ≤ ∑ i, (D.tile i).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (D.tile i).localAngle_nonneg _)
    rw [hsum3] at hle3
    linarith [S.hA.hα, S.hA.hβ, S.hA.hrel]
  have htot := Erdos634.PinPlumbing.pin_angle_sum_interior D.toDissection hRint
  have hbase : 0 < r → ∀ (t : Fin N) (k m : Fin 3), k ≠ m →
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x' (((0 : ℕ) : ℝ) + 1) (ηw r 0) →
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x' ((0 : ℕ) : ℝ) (ηw r 0 + 1) →
      (∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x' (r : ℝ)) →
      (D.tile t).localAngle (lpG (e : ℝ) (f : ℝ) ε x' ((0 : ℕ) : ℝ) (ηw r 0 + 1)) = β := by
    intro _ t k m hkm' hk' hm' hle'
    rw [hlv] at hle'
    have hRe : lpG (e : ℝ) (f : ℝ) ε x' ((0 : ℕ) : ℝ) (ηw r 0 + 1) = lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ) := by
      rw [hsh]; exact lpG_congr (by simp) (by unfold ηw; simp)
    rw [hRe] at hm' ⊢
    -- `t` is none of the three tiles (it lies east of the diagonal)
    have west : ∀ {t' : Fin N} {i : Fin 3}, -lvG (e : ℝ) (f : ℝ) ε x (s : ℝ) < GSG (e : ℝ) (f : ℝ) ε ((D.tile t').pts i) →
        t ≠ t' := fun {t'} {i} h => ne_of_F (D := D) (GSG (e : ℝ) (f : ℝ) ε) hle' h
    have nN : t ≠ tN := west (i := iw) (by rw [← haR]; exact hiw)
    have nV : t ≠ tV := by
      obtain ⟨k2, m2, j2, -, -, -, -, hm2, -⟩ := htV
      refine west (i := m2) ?_
      rw [hm2, GSG_lp hε]
      refine neg_lt_neg (lvG_lt hu huv ?_)
      rw [ed1, ed2, ← haR]; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) 1)]
    have nU : t ≠ tU := by
      obtain ⟨k2, m2, j2, -, -, -, hk2, -, -⟩ := htU
      refine west (i := k2) ?_
      rw [hk2, GSG_lp hε]
      refine neg_lt_neg (lvG_lt hu huv ?_)
      rw [ed2, ← haR]; linarith
    have hnz : (D.tile t).localAngle (lpG (e : ℝ) (f : ℝ) ε x (a : ℝ) (r : ℝ)) ≠ 0 := by
      rw [← hm']; exact vertex_angle_ne_zero S t m
    exact residue_betaB_total D.toDissection D.model (fun i => (D.tiles_congruent i).symm) S.hA.hrel S.hA.hγdef S.hA.hirr
      S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' S.hM.hγ' htot {tN, tV, tU}
      hsum3 t (by simp [nN, nV, nU]) hnz
  have key := col_orient' C' r (by omega) (by omega) hnear' hint' (P' := P'e) (Q' := Q'e) hfP' hfQ' hP'm hQ'm
    hclP hclQ hbase
  refine ⟨?_, by rw [hRq, hQq] at hint'; exact hint'⟩
  intro j hj
  obtain ⟨t, ht⟩ := key (r - 1 - j) (by omega)
  have hi : ((r - 1 - j : ℕ) : ℝ) = (r : ℝ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hηw : ηw r (r - 1 - j) = (j : ℝ) := by unfold ηw; rw [hi]; ring
  have hsj : ((s - 1 - j : ℕ) : ℝ) = (s : ℝ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  refine ⟨t, hasV_congr ht ?_ ?_ ?_⟩
  · rw [hsh, hηw]; exact lpG_congr (by rw [hi, hsj, ← haR]; ring) rfl
  · rw [hsh, hηw]; exact lpG_congr (by rw [hi, hsj, ← haR]; ring) rfl
  · rw [hsh, hηw]; exact lpG_congr (by rw [hi, hsj, ← haR]; ring) rfl


end Erdos634.Draft.BRPFW4
