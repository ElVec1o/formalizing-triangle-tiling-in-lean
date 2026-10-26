import Mathlib
import Erdos634.Draft.BRPFW4Bridge1
import Erdos634.Draft.BRPFW4Mixed5

/-!
Credit: Michael Beeson and Rosu (Lemma 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, blocker 2 (M3b): transport of tile data along the normalising isometry  (NOTE/UNAUDITED)
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG

variable {N : ℕ}

theorem hasV_transport {D₀ D : CongruentDissection N} (g : Plane ≃ᵢ Plane)
    (hD : ∀ i m, (D.tile i).pts m = g ((D₀.tile i).pts m)) {t : Fin N} {A B C : Plane}
    (h : HasV D₀ t A B C) : HasV D t (g A) (g B) (g C) := by
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h
  exact ⟨k, m, j, hkm, hkj, hmj, by rw [hD, hk], by rw [hD, hm], by rw [hD, hj]⟩

theorem localAngle_transport {D₀ D : CongruentDissection N} (g : Plane ≃ᵢ Plane)
    (hD : ∀ i m, (D.tile i).pts m = g ((D₀.tile i).pts m)) (t : Fin N) (k : Fin 3) :
    (D.tile t).localAngle ((D.tile t).pts k) = (D₀.tile t).localAngle ((D₀.tile t).pts k) := by
  rw [Tri.localAngle_vertex, Tri.localAngle_vertex]
  unfold cornerAngle
  rw [hD, hD, hD]
  exact g.toRealAffineIsometryEquiv.toAffineIsometry.angle_map _ _ _

theorem hasV_third_eq {D : CongruentDissection N} {t : Fin N} {A B C C' : Plane} (h : HasV D t A B C)
    (h' : HasV D t A B C') : C = C' := by
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h
  obtain ⟨k', m', j', hkm', hkj', hmj', hk', hm', hj'⟩ := h'
  have hinj := (D.tile t).indep.injective
  have e1 : k = k' := hinj (hk.trans hk'.symm)
  have e2 : m = m' := hinj (hm.trans hm'.symm)
  subst e1; subst e2
  have : ∀ k m j j' : Fin 3, k ≠ m → k ≠ j → m ≠ j → k ≠ j' → m ≠ j' → j = j' := by decide
  rw [← hj, ← hj', this k m j j' hkm hkj hmj hkj' hmj']

variable {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

/-- a tile on the base line with the `c` edge `[x(ξ,0), x(ξ+1,0)]` and `α` at the western end is `Δ_{ξ,0}`: the same tile -/
theorem hasV_of_alpha_c_edge (C : CtxBase D e f α β γ L ax ay ε x) {ξ : ℝ} {t : Fin N} {k m : Fin 3} (hkm : k ≠ m)
    (hk : (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ξ 0)
    (hm : (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) 0)
    (hαk : (D.tile t).localAngle ((D.tile t).pts k) = α) :
    HasV D t (lpG (e : ℝ) (f : ℝ) ε x ξ 0) (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) 0) (lpG (e : ℝ) (f : ℝ) ε x ξ (0 + 1)) := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  obtain ⟨j₃, hjk, hjm⟩ := MarchInduction.fin3_third k m hkm
  have hkj : k ≠ j₃ := Ne.symm hjk
  have hmj : m ≠ j₃ := Ne.symm hjm
  have hang := angle_at_vertexG D S.tile S.hM t hkm hkj hmj
  have hdd : dist ((D.tile t).pts k) ((D.tile t).pts m) = (f : ℝ) ^ 2 := by
    rw [hk, hm]; exact dist_step_uG hu huv hε ξ 0
  have hαβ := alpha_ne_beta S
  have hle : ∀ i, GHG (f : ℝ) ((D.tile t).pts i) ≤ -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * 0) := by
    intro i
    rw [GHG_apply]
    have := (S.pts_mem t i).1
    have := S.c_pos
    nlinarith
  rcases sides_of_c_edgeG D S.tile S.hM t hkm hkj hmj hdd with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · exfalso
    have := hang.2.1 (by rw [dist_comm]; exact s2)
    rw [hαk] at this; exact hαβ this
  · exact row_edge_UG S hε hkm hkj hmj hk hm hle s1 s2

end Erdos634.Draft.BRPFW4
