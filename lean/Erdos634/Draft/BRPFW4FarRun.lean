import Mathlib
import Erdos634.Draft.BRPFW4Far

/-!
# BRPF W4, session S3: far tiles from a run of near tiles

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
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmDRowFar Erdos634.Draft.ThmDRowIntervals

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem hfar_of_near_run (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ) (hw0 : 0 < w) (hwv : w < f)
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
      ¬ Straddles ((D.tile ed.1).edge ed.2) Q' (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ))) :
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
  set g := GSG (e : ℝ) (f : ℝ) ε with hgdef
  set c : ℝ := -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) with hcdef
  have hg : g ≠ 0 := GSG_ne hu huv hε
  have hPQ : P ≠ Q := by
    rw [hPdef, hQdef]; exact lpG_ne_eta hu huv hwR.ne'
  have hdiag : ∀ η : ℝ, g (lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η) = c := by
    intro η
    rw [hgdef, GSG_lp hε, show (w : ℝ) - η + η = w by ring]
  have hP' : P = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - w) w := lpG_congr (by ring) rfl
  have hQ' : Q = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - 0) 0 := lpG_congr (by ring) rfl
  have hS : segment ℝ P Q ⊆ {y | g y = c} := by
    intro y hy
    rw [hP', hQ'] at hy
    obtain ⟨η, -, -, rfl⟩ := diag_seg_paramG hy
    exact hdiag η
  have hwall : ∀ y ∈ openSegment ℝ P Q, ∀ j, y ∉ interior (D.tile j).carrier := near_wall C w hw0 hnear
  have hsumF := run_partition D.toDissection g hg c hPQ hfP' hfQ' hP'm hQ'm hS hint hwall hclP hclQ
  refine hfar_of_near_data C w hw0 hwv hnear
    ((D.toDissection.lineChain g c).filter (fun ed => (D.tile ed.1).edge ed.2 ⊆ segment ℝ P Q))
    (fun ed he => (Finset.mem_filter.mp he).1) (fun ed he => (Finset.mem_filter.mp he).2) hsumF ?_
  intro e₁ h₁ e₂ h₂ hne
  have h₁' := (Finset.mem_filter.mp h₁).1
  have h₂' := (Finset.mem_filter.mp h₂).1
  obtain ⟨-, -, hle₁⟩ := Dissection.mem_lineChain.mp h₁'
  obtain ⟨-, -, hle₂⟩ := Dissection.mem_lineChain.mp h₂'
  exact D.toDissection.sameside_edges_subsingleton g c hg hne
    ((D.tile e₁.1).carrier_subset_halfplane g c hle₁)
    ((D.tile e₂.1).carrier_subset_halfplane g c hle₂)
    (D.toDissection.lineChain_edge_subset h₁') (D.toDissection.lineChain_edge_subset h₂')


end Erdos634.Draft.BRPFW4
