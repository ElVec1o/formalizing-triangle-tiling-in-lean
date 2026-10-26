import Mathlib
import Erdos634.Draft.BRPFW4L34c4

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 helper pieces c5: the stopped block of the typed chain, back in the original frame  (NOTE/UNAUDITED)
`pull_axis`: a `HasV` of the normalised dissection on the axis segment `[(s1,0),(s2,0)]` with third vertex above the axis is a `HasV` of `D₀` on `[P0 + s1 e, P0 + s2 e]` with the third vertex to the north.
`block_run`, `block_stopStart`, `block_stopEnd`, `block_ang1`, `block_ang2`: the run, the two stops and the two end angles of the block found by `chain_pig`, as statements about `D₀`.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord Erdos634.Draft.W2E1 Erdos634.Draft.APrimeSeat1

variable {N : ℕ}

section pull

variable {D₀ D : CongruentDissection N} {g : Plane ≃ᵢ Plane} {P0 e : Plane}

theorem pull_axis (hD : ∀ i m, (D.tile i).pts m = g ((D₀.tile i).pts m))
    (hgl : ∀ s : ℝ, g (P0 + s • e) = mkPt s 0) (hgc : ∀ z : Plane, (g (P0 + z)) 1 = cross e z)
    {t : Fin N} {s1 s2 : ℝ} {W : Plane} (hW : 0 < W 1) (h : HasV D t (mkPt s1 0) (mkPt s2 0) W) :
    ∃ W₀ : Plane, HasV D₀ t (P0 + s1 • e) (P0 + s2 • e) W₀ ∧ 0 < cross e (W₀ - P0) := by
  refine ⟨g.symm W, ?_, ?_⟩
  · refine hasV_pullback (D₀ := D₀) (D := D) g hD ?_
    rw [hgl, hgl, g.apply_symm_apply]; exact h
  · have := hgc (g.symm W - P0)
    rw [add_sub_cancel, g.apply_symm_apply] at this
    rw [← this]; exact hW

theorem cross_shift (e P0 W : Plane) (u : ℝ) : cross e (W - (P0 + u • e)) = cross e (W - P0) := by
  simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

end pull

section block

variable {D₀ D : CongruentDissection N} {g : Plane ≃ᵢ Plane} {m k : ℕ} {P0 e : Plane} {L ax ay : ℝ}
  {α β γ : ℝ} {mm : ℕ} {X : ℕ → ℝ} {tile : ℕ → Fin N} {τ : ℕ → Ty}

/-- on a block of `C` letters the positions advance by `c = f^2` -/
theorem block_X (Ch : ChainG D m k L mm X tile τ) {a h : ℕ} (hle : a + h ≤ mm)
    (hC : ∀ i, i < h → τ (a + i) = Ty.C1 ∨ τ (a + i) = Ty.C2) :
    ∀ i, i ≤ h → X (a + i) = X a + (i : ℝ) * (k : ℝ) ^ 2 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := Ch.hstep (a + i) (by omega)
    have h2 : (τ (a + i)).lenG (m : ℝ) (k : ℝ) = (k : ℝ) ^ 2 := by
      rcases hC i (by omega) with h | h <;> rw [h] <;> simp [Ty.lenG]
    rw [show a + (i + 1) = a + i + 1 by ring, h1, h2, ih (by omega)]; push_cast; ring

variable (S : SetupG D m k α β γ L ax ay)
  (hD : ∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m'))
  (hgl : ∀ s : ℝ, g (P0 + s • e) = mkPt s 0) (hgc : ∀ z : Plane, (g (P0 + z)) 1 = cross e z)
  (Ch : ChainG D m k L mm X tile τ) {a h : ℕ}
  (hle : a + h ≤ mm) (hC : ∀ i, i < h → τ (a + i) = Ty.C1 ∨ τ (a + i) = Ty.C2)

include S hD hgl hgc Ch hle hC

/-- the run of the block, in the original frame -/
theorem block_run :
    CRunT D₀ ((k : ℝ) ^ 2) (P0 + X a • e) e h (fun i => tile (a + i)) := by
  intro i hi
  have hX := block_X Ch hle hC
  obtain ⟨W, hW, hV⟩ := baseTile_hasV S (Ch.htile (a + i) (by omega))
  have h2 : (τ (a + i)).lenG (m : ℝ) (k : ℝ) = (k : ℝ) ^ 2 := by
    rcases hC i hi with h | h <;> rw [h] <;> simp [Ty.lenG]
  rw [h2, hX i hi.le] at hV
  obtain ⟨W₀, hV0, hn⟩ := pull_axis hD hgl hgc hW hV
  refine ⟨W₀, ?_, ?_⟩
  · have e1 : P0 + (X a + (i : ℝ) * (k : ℝ) ^ 2) • e = (P0 + X a • e) + ((i : ℝ) * (k : ℝ) ^ 2) • e := by module
    have e2 : P0 + (X a + (i : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) ^ 2) • e
        = (P0 + X a • e) + (((i : ℝ) + 1) * (k : ℝ) ^ 2) • e := by module
    rw [e1, e2] at hV0; exact hV0
  · rw [cross_shift]; exact hn

end block

end Erdos634.Draft.BRPFW4
