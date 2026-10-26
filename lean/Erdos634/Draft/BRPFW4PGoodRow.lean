import Mathlib
import Erdos634.Draft.BRPFW4PGood
import Erdos634.Draft.ThmDWall
import Erdos634.Draft.BRPFW4FarRun
import Erdos634.Draft.BRPFW4Orient2

/-!
# BRPF W4, session S3: PGoodRow: the far row from a good P (hfar_of_near_good, row_orient_full_gen)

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

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem out_beyond_frontier {K : Set Plane} (hK : Convex ℝ K) {P Q : Plane} (hPQ : P ≠ Q)
    (hint : openSegment ℝ P Q ⊆ interior K) (hQ : Q ∉ interior K) :
    ∀ y ∈ openSegment ℝ Q (AffineMap.lineMap P Q (2 : ℝ)), y ∉ K := by
  intro y hy hyK
  set d : Plane := Q - P with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hPQ)
  have hmid : P + (1 / 2 : ℝ) • d ∈ interior K := by
    apply hint
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hd]; module
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hy
  have hτ : 1 < 1 + τ := by linarith
  have hyτ : AffineMap.lineMap Q (AffineMap.lineMap P Q (2 : ℝ)) τ = P + (1 + τ) • d := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hd]
    module
  rw [hyτ] at hyK
  have := Erdos634.Draft.ThmDRowFar.end_not_beyond' hK hd0 hmid hyK (1 + τ) hτ rfl
  have hQe : P + d = Q := by rw [hd]; abel
  rw [hQe] at this
  exact hQ this

theorem hfar_of_near_goodG (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ) (hw0 : 0 < w) (hwv : w < f)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)))
    (hPG : PGood D (e : ℝ) (f : ℝ) ε x α β (w : ℝ))
    (hQ : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier)
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
      interior D.target.carrier) :
    ∀ i : ℕ, i < w → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) ∧
      ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  set P := lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) with hPdef
  set Q := lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 with hQdef
  have hPQ : P ≠ Q := lpG_ne_eta hu huv hwR.ne'
  have hGP : GSG (e : ℝ) (f : ℝ) ε P = -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) := by
    rw [hPdef, GSG_lp hε]; congr 1; congr 1; ring
  have hGQ : GSG (e : ℝ) (f : ℝ) ε Q = -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) := by
    rw [hQdef, GSG_lp hε]; congr 1; congr 1; ring
  obtain ⟨P', hGP', hP'm, hclP⟩ := hPG.diagclamp
  set Q' : Plane := AffineMap.lineMap P Q (2 : ℝ) with hQ'
  have hGQ' : GSG (e : ℝ) (f : ℝ) ε Q' = -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) := by
    rw [hQ', Erdos634.Draft.ThmDRun.lineMap_lin, hGP, hGQ]; ring
  have hQ'm : Q ∈ openSegment ℝ P Q' := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hQ']
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have hout := out_beyond_frontier D.target.convex hPQ hint hQ.2
  exact hfar_of_near_run C w hw0 hwv hnear hint (P' := P') (Q' := Q') (by rw [hGP', hGP]) hGQ' hP'm hQ'm
    (fun ed _ => hclP ed.1 ed.2)
    (fun ed _ => not_straddles_of_outside D.toDissection
      (fun y hy => hout y (by rw [openSegment_symm]; exact hy)) ed.1 ed.2)

/-- **The row step with a good end.** -/
theorem row_orient_full_genG (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ) (hw0 : 0 < w) (hwv : w < f)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)))
    (hPG : PGood D (e : ℝ) (f : ℝ) ε x α β (w : ℝ))
    (hQ : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier)
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
      interior D.target.carrier) :
    ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i + 1)) := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  have hfar := hfar_of_near_goodG C w hw0 hwv hnear hPG hQ hint
  have hint' : ∀ i : ℕ, i + 1 < w → lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∈ interior D.target.carrier := by
    intro i hi
    have hiR : (i : ℝ) + 1 < w := by exact_mod_cast hi
    apply hint
    have hseg := lp_diag_mem_segG (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (s := (w : ℝ))
      (η₁ := (w : ℝ)) (η₂ := 0) (η := ηw w i) hwR.ne'
      (by rw [min_eq_right hwR.le]; unfold ηw; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      (by rw [max_eq_left hwR.le]; unfold ηw; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have ed1 : lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - ηw w i) (ηw w i) :=
      lpG_congr (by unfold ηw; ring) rfl
    have hP' : lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - w) w := lpG_congr (by ring) rfl
    have hQ' : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - 0) 0 := lpG_congr (by ring) rfl
    rw [ed1]
    refine mem_openSegment_of_ne_left_right ?_ ?_ ?_
    · rw [hP']; intro h
      have := lpG_eta_eq hu huv h.symm
      unfold ηw at this; linarith
    · rw [hQ']; intro h
      have := lpG_eta_eq hu huv h.symm
      unfold ηw at this; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · rw [hP', hQ'] at *
      simpa [hP', hQ'] using hseg
  have hP1 : lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) = lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) :=
    lpG_congr (by simp) (by unfold ηw; simp)
  refine row_orient_gen C w hnear hfar hint' (fun hw tW tE hne hvW hvE a a' hW hE => ?_)
  rw [hP1] at hvW hvE hW hE
  exact hPG.fan tW tE hne hvW hvE a a' hW hE


end Erdos634.Draft.BRPFW4
