import Mathlib
import Erdos634.Draft.BRPFW4Vertex
import Erdos634.Draft.BRPFW4Far
import Erdos634.Draft.BRPFW4Trap

/-!
# BRPF W4, session S3: PGood: the good point P on a side (fan, angle sum, clamps)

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

variable {N : ℕ}

structure PGood (D : CongruentDissection N) (e f ε x α β η : ℝ) : Prop where
  mem : lpG e f ε x 0 η ∈ D.target.carrier
  fan : ∀ (tW tE : Fin N), tW ≠ tE → (∃ k, (D.tile tW).pts k = lpG e f ε x 0 η) →
    (∃ k, (D.tile tE).pts k = lpG e f ε x 0 η) → ∀ a a' : Ang,
    (D.tile tW).localAngle (lpG e f ε x 0 η) = angValB α β a →
    (D.tile tE).localAngle (lpG e f ε x 0 η) = angValB α β a' →
    ∃ m : Cnt, FanB (Cnt.add (Cnt.add a.cnt a'.cnt) m)
  usum : ∃ U : Finset (Fin N), ∑ i ∈ U, (D.tile i).localAngle (lpG e f ε x 0 η) = Real.pi ∧
    ∀ τ k, (D.tile τ).pts k = lpG e f ε x 0 η → τ ∈ U
  rowclamp : ∃ s0 : ℝ, 0 < s0 ∧ ∀ (Q : Plane) (i : Fin N) (k : Fin 3),
    ¬ Straddles ((D.tile i).edge k) (lpG e f ε x (-s0) η) (lpG e f ε x 0 η) Q
  diagclamp : ∃ P' : Plane, GSG e f ε P' = GSG e f ε (lpG e f ε x 0 η) ∧
    lpG e f ε x 0 η ∈ openSegment ℝ P' (lpG e f ε x η 0) ∧
    ∀ (i : Fin N) (k : Fin 3),
      ¬ Straddles ((D.tile i).edge k) P' (lpG e f ε x 0 η) (lpG e f ε x η 0)


theorem PGood.toRow {e f ε x α β η : ℝ} {D : CongruentDissection N} (h : PGood D e f ε x α β η) : PRow D e f ε x η :=
  ⟨h.mem, h.rowclamp⟩

end Erdos634.Draft.BRPFW4
