import Erdos634.Draft.BeesonL85E

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (ii), BM-L75, STEP R4d(c): helpers for the opposite-ray tails

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 proof), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`edge_cone` (cone of a tile at an open-edge point), `vertex_dir` (vertex cone direction), `crX_opp` / `onSide_flip` (reversal of the line `XY` into `X'Y` with `X' = Y + r (Y - X)`), `crX_seg`, `onSide_pos`.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL85

variable {N : ℕ}

noncomputable def sgn (σ : Bool) : ℝ := if σ then 1 else -1

theorem sgn_cases (σ : Bool) : sgn σ = 1 ∨ sgn σ = -1 := by cases σ <;> simp [sgn]

theorem crX_eq (X Y P : Plane) : crX X Y P = cross (Y - X) (P - X) := by simp [crX, crs_toV2]

theorem crX_opp (X Y X' P : Plane) {r : ℝ} (hX' : X' = Y + r • (Y - X)) : crX X' Y P = -r * crX X Y P := by
  subst hX'
  rw [crX_eq, crX_eq]
  simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem onSide_flip (D : Dissection N) (τ : Bool) {X Y X' : Plane} {r : ℝ} (hr : 0 < r) (hX' : X' = Y + r • (Y - X))
    (i : Fin N) (m : Fin 3) : OnSide D τ X' Y i m ↔ OnSide D (!τ) X Y i m := by
  cases τ <;> simp [OnSide, crX_opp X Y X' _ hX'] <;> (constructor <;> intro h <;> nlinarith)

theorem onSide_pos (D : Dissection N) {σ : Bool} {X Y : Plane} {i : Fin N} {m : Fin 3} (h : OnSide D σ X Y i m) :
    0 < sgn σ * crX X Y ((D.tile i).pts m) := by
  cases σ <;> simp [OnSide, sgn] at h ⊢ <;> linarith

theorem crX_seg {X Y P : Plane} (h : P ∈ segment ℝ X Y) : crX X Y P = 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  rw [crX_eq]
  have : a = 1 - b := by linarith
  subst this
  simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem edge_cone (T : Tri) (m : Fin 3) (w u Z : Plane) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1)
    (c1 : cross w (T.pts (m + 1) - Z) = 0) (c2 : cross w (T.pts (m + 2) - Z) = 0)
    (hW : 0 < sg * cross w (T.pts m - Z)) (hZ : Z ∈ openSegment ℝ (T.pts (m + 1)) (T.pts (m + 2)))
    (hu : 0 < sg * cross w u) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s : ℝ, 0 < s → s ≤ s0 → Z + s • u ∈ interior T.carrier := by
  have _ := hsg
  refine cone_into_tile T (m + 1) (sg • w) u Z ?_ ?_ ?_ ?_ ?_
  · rw [cross_smul_left, c1]; ring
  · rw [Erdos634.Draft.BeesonL84.fin3_p11, cross_smul_left, c2]; ring
  · rw [Erdos634.Draft.BeesonL84.fin3_p12, cross_smul_left]; exact hW
  · rw [Erdos634.Draft.BeesonL84.fin3_p11]; exact hZ
  · rw [cross_smul_left]; exact hu

theorem vertex_dir (T : Tri) (m : Fin 3) (Z : Plane) (hZ : T.pts (m + 1) = Z ∨ T.pts (m + 2) = Z) :
    ∃ V : Plane, (V = T.pts (m + 1) ∨ V = T.pts (m + 2)) ∧ V ≠ Z ∧
      ∀ s : ℝ, 0 < s → s < 1 / 2 → Z + s • ((V - Z) + (T.pts m - Z)) ∈ interior T.carrier := by
  have hk1 : ∀ m : Fin 3, m + 1 + 1 = m + 2 := fun m => Erdos634.Draft.BeesonL84.fin3_p11 m
  have hk2 : ∀ m : Fin 3, m + 1 + 2 = m := fun m => Erdos634.Draft.BeesonL84.fin3_p12 m
  have hk3 : ∀ m : Fin 3, m + 2 + 1 = m := by decide
  have hk4 : ∀ m : Fin 3, m + 2 + 2 = m + 1 := by decide
  have hne : ∀ a b : Fin 3, a ≠ b → T.pts a ≠ T.pts b := fun a b h h' => h (T.indep.injective h')
  have d12 : ∀ m : Fin 3, m + 1 ≠ m + 2 := by decide
  have d1 : ∀ m : Fin 3, m + 1 ≠ m := by decide
  have d2 : ∀ m : Fin 3, m + 2 ≠ m := by decide
  rcases hZ with rfl | rfl
  · refine ⟨T.pts (m + 2), Or.inr rfl, (hne _ _ (d12 m).symm), ?_⟩
    intro s h0 h1
    have := vertex_cone T (m + 1) s h0 h1
    rwa [hk1, hk2] at this
  · refine ⟨T.pts (m + 1), Or.inl rfl, (hne _ _ (d12 m)), ?_⟩
    intro s h0 h1
    have := vertex_cone T (m + 2) s h0 h1
    rw [hk3, hk4, add_comm (T.pts m - T.pts (m + 2))] at this
    exact this

end Erdos634.Draft.BeesonL85

#print axioms Erdos634.Draft.BeesonL85.edge_cone
#print axioms Erdos634.Draft.BeesonL85.vertex_dir
#print axioms Erdos634.Draft.BeesonL85.onSide_flip
