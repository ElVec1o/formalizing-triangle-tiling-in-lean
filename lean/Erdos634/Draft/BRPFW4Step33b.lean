import Mathlib
import Erdos634.Draft.BRPFW4Orient2

/-!
# BRPF W4, session S3: L32Hyp (the induction hypothesis form of Lemma 32), congruence lemmas, interior diagonal vertices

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

/-- **Lemma 32 (trapezoid lemma), as the hypothesis of the induction**: for `1 ≤ r < s ≤ n`, `i0 + r < s`, `T(s,r)` and a tile
north of `ℓ_r` with `α` at `x(i0,r)` and a `b`-edge east cannot coexist. -/
def L32HypG (D : CongruentDissection N) (e f ε x α : ℝ) (n : ℕ) : Prop :=
  ∀ s r i0 : ℕ, 1 ≤ r → r < s → s ≤ n → i0 + r < s → TrapG D e f ε x s r →
    BEastG D e f ε x α (i0 : ℝ) (r : ℝ) → False

theorem UTG_congr {e f ε x a b a' b' : ℝ} (h : UTG D e f ε x a b) (ha : a = a') (hb : b = b') : UTG D e f ε x a' b' := by
  subst ha hb; exact h

theorem DTG_congr {e f ε x a b a' b' : ℝ} (h : DTG D e f ε x a b) (ha : a = a') (hb : b = b') : DTG D e f ε x a' b' := by
  subst ha hb; exact h

theorem BEastG_congr {e f ε x α a b a' b' : ℝ} (h : BEastG D e f ε x α a b) (ha : a = a') (hb : b = b') :
    BEastG D e f ε x α a' b' := by
  subst ha hb; exact h

/-- interior diagonal vertices are interior to the target -/
theorem diag_vertex_interior (S : SetupG D e f α β γ L ax ay) (hε : ε ^ 2 = 1) {w : ℕ} (hw : 0 < w) {η : ℝ}
    (hη0 : 0 < η) (hηw : η < w)
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
      interior D.target.carrier) :
    lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η ∈ interior D.target.carrier := by
  have hu := S.e0
  have huv := S.hef'
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  apply hint
  have hseg := lp_diag_mem_segG (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (s := (w : ℝ))
    (η₁ := (w : ℝ)) (η₂ := 0) (η := η) hwR.ne'
    (by rw [min_eq_right hwR.le]; exact hη0.le) (by rw [max_eq_left hwR.le]; exact hηw.le)
  have hP' : lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - w) w := lpG_congr (by ring) rfl
  have hQ' : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - 0) 0 := lpG_congr (by ring) rfl
  rw [hP', hQ']
  refine mem_openSegment_of_ne_left_right ?_ ?_ hseg
  · intro h
    have := lpG_eta_eq hu huv h.symm
    linarith
  · intro h
    have := lpG_eta_eq hu huv h.symm
    linarith


end Erdos634.Draft.BRPFW4
