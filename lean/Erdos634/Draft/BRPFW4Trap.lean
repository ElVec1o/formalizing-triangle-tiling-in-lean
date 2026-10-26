import Mathlib
import Erdos634.Draft.BRPFW4Lines
import Erdos634.Draft.SideRunGJChord

/-!
# BRPF W4, session S3 (C4 part 2): `TrapG` (printed `T(s,r)`), `HG`, the interior sector dichotomy `UDG`, `PRow` at a point `P`, `west_outsideG`, `trap_nablaG`, for the paper's tile

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32, 33; Def. 11.1), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Script ports of `ThmDStep33` (defs, `sector_dichotomy_UD`), `ThmDL32A` (`straddles_symm`, `trap_nabla`), `ThmDPRow`, `ThmDSector4.west_outside`.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

/-- **`T(s,r)` occurs**: the trapezoid of Beeson-Rosu Def. 11.1 (`Δ_{i,j}`: `j < r`, `i + j ≤ s - 1`; `∇_{i,j}`: `j < r`, `i + j ≤ s - 2`). -/
def TrapG (D : CongruentDissection N) (u v ε x : ℝ) (s r : ℕ) : Prop :=
  (∀ i j : ℕ, j < r → i + j + 1 ≤ s → UTG D u v ε x (i : ℝ) (j : ℝ)) ∧
  (∀ i j : ℕ, j < r → i + j + 2 ≤ s → DTG D u v ε x (i : ℝ) (j : ℝ))

/-- `H(w)`: the triangle `U x(w,0) x(0,w)` is quadratically tiled -/
def HG (D : CongruentDissection N) (u v ε x : ℝ) (w : ℕ) : Prop := TrapG D u v ε x w w

theorem sector_dichotomy_UDG (C : CtxBase D e f α β γ L ax ay ε x) {ξ η : ℝ}
    (hx : lpG (e : ℝ) (f : ℝ) ε x ξ η ∈ interior D.target.carrier)
    (u1 : UTG D (e : ℝ) (f : ℝ) ε x (ξ - 1) η) (u2 : UTG D (e : ℝ) (f : ℝ) ε x ξ (η - 1))
    (d3 : DTG D (e : ℝ) (f : ℝ) ε x (ξ - 1) (η - 1)) (d4 : DTG D (e : ℝ) (f : ℝ) ε x (ξ - 1) η)
    (d5 : DTG D (e : ℝ) (f : ℝ) ε x ξ (η - 1)) :
    UTG D (e : ℝ) (f : ℝ) ε x ξ η ∨ BEastG D (e : ℝ) (f : ℝ) ε x α ξ η := by
  obtain ⟨t1, h1⟩ := u1
  obtain ⟨t2, h2⟩ := u2
  obtain ⟨t3, h3⟩ := d3
  obtain ⟨t4, h4⟩ := d4
  obtain ⟨t5, h5⟩ := d5
  refine sector_dichotomyG C hx (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5) ?_ ?_ ?_ ?_ ?_
  · exact hasV_congr h1 rfl (lpG_congr (by ring) rfl) rfl
  · exact hasV_congr h2 rfl rfl (lpG_congr rfl (by ring))
  · exact hasV_congr h3 (lpG_congr (by ring) rfl) (lpG_congr rfl (by ring)) (lpG_congr (by ring) (by ring))
  · exact hasV_congr h4 (lpG_congr (by ring) rfl) rfl (lpG_congr (by ring) rfl)
  · exact hasV_congr h5 rfl (lpG_congr rfl (by ring)) (lpG_congr rfl (by ring))


theorem straddles_symm {E : Set Plane} {P' P Q : Plane} : Straddles E P' P Q ↔ Straddles E Q P P' := by
  unfold Straddles
  rw [openSegment_symm ℝ P' P, openSegment_symm ℝ P Q]
  exact And.comm

/-- the `i`-th `∇` of the row below `ℓ_r` as `HasV` with real coordinates -/
theorem trap_nablaG {s r : ℕ} (Tt : TrapG D (e : ℝ) (f : ℝ) ε x s r) (hr : 1 ≤ r) {i : ℕ} (hi : i + r + 1 ≤ s) :
    ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) ((r : ℝ) - 1)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (r : ℝ))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (r : ℝ)) := by
  obtain ⟨t, ht⟩ := Tt.2 i (r - 1) (by omega) (by omega)
  have hc : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_pred (by omega)
  refine ⟨t, hasV_congr ht (lpG_congr rfl hc) (lpG_congr rfl (by rw [hc]; ring)) (lpG_congr rfl (by rw [hc]; ring))⟩


/-- west of a point of a side line is outside the target -/
theorem west_outsideG (S : SetupG D e f α β γ L ax ay) {ε x η : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hside : (ε = 1 ∧ gA ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 η) = 0) ∨
      (ε = -1 ∧ gB L ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 η) = 0)) {δ : ℝ} (hδ : 0 < δ) :
    lpG (e : ℝ) (f : ℝ) ε x (0 - δ) η ∉ D.target.carrier := by
  intro hmem
  rcases hside with ⟨rfl, h0⟩ | ⟨rfl, h0⟩
  · have := S.bwd1G (ξ := 0) (η := η) hδ hmem
    linarith
  · have := S.bwdmG (ξ := 0) (η := η) hδ hmem
    linarith



structure PRow (D : CongruentDissection N) (e f ε x η : ℝ) : Prop where
  mem : lpG e f ε x 0 η ∈ D.target.carrier
  rowclamp : ∃ s0 : ℝ, 0 < s0 ∧ ∀ (Q : Plane) (i : Fin N) (k : Fin 3),
    ¬ Straddles ((D.tile i).edge k) (lpG e f ε x (-s0) η) (lpG e f ε x 0 η) Q

theorem PRow_of_frontierG (C : CtxBase D e f α β γ L ax ay ε x) {η : ℝ}
    (hPf : lpG (e : ℝ) (f : ℝ) ε x 0 η ∈ frontier D.target.carrier)
    (hside : (ε = 1 ∧ gA ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 η) = 0) ∨
      (ε = -1 ∧ gB L ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 η) = 0)) :
    PRow D (e : ℝ) (f : ℝ) ε x η := by
  refine ⟨D.target.isCompact.isClosed.frontier_subset hPf, 1, one_pos, fun Q i k => ?_⟩
  have hout : ∀ y ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x (-1) η) (lpG (e : ℝ) (f : ℝ) ε x 0 η),
      y ∉ D.target.carrier := by
    intro y hy
    rw [openSegment_eq_image_lineMap] at hy
    obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hy
    rw [lineMap_lpG]
    have := west_outsideG C.S C.hε hside (δ := 1 - τ) (by linarith)
    rwa [show lpG (e : ℝ) (f : ℝ) ε x (-1 + τ * (0 - -1)) (η + τ * (η - η))
      = lpG (e : ℝ) (f : ℝ) ε x (0 - (1 - τ)) η from lpG_congr (by ring) (by ring)]
  exact not_straddles_of_outside D.toDissection hout i k


end Erdos634.Draft.BRPFW4
