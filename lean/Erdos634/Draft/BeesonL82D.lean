import Erdos634.Draft.BeesonL82C

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP M3a: `OnSide` / `Supp` for chain edges of the scaled wall `[Q, R]`, `R = Q + rho (Y - Q)`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Near chain `lineChain g g0` ↔ `OnSide D (decide (eps = -1))`, far chain `lineChain (-g) (-g0)` ↔ `OnSide D (!decide (eps = -1))`, for `eps = ±1`, `g = g0 + eps * cross (Y-Q) (. - Q)`.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL81

namespace Erdos634.Draft.BeesonL82

variable {N : ℕ}

theorem crX_scale (Q Y z : Plane) (ρ : ℝ) : crX Q (Q + ρ • (Y - Q)) z = ρ * cross (Y - Q) (z - Q) := by
  rw [crX_eq, add_sub_cancel_left]; simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

theorem decide_neg_eq (eps : ℝ) (heps : eps = 1 ∨ eps = -1) : decide (-eps = -1) = !decide (eps = -1) := by
  rcases heps with rfl | rfl <;> norm_num

theorem chain_sign (D : Dissection N) {Q Y : Plane} {ρ : ℝ} (hρ : 0 < ρ) (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ) (hg : g ≠ 0)
    (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) (heps : eps = 1 ∨ eps = -1) {e : Fin N × Fin 3}
    (he : e ∈ D.lineChain g g0) : OnSide D (decide (eps = -1)) Q (Q + ρ • (Y - Q)) e.1 (e.2 + 2) := by
  obtain ⟨h1, h2, h3⟩ := Dissection.mem_lineChain.mp he
  have hlt : g ((D.tile e.1).pts (e.2 + 2)) < g0 :=
    lt_of_le_of_ne (h3 _) (third_off (D.tile e.1) g g0 hg e.2 h1 h2)
  have hk := hgf ((D.tile e.1).pts (e.2 + 2))
  unfold OnSide
  rw [crX_scale]
  rcases heps with rfl | rfl
  · have hd : (decide ((1:ℝ) = -1)) = false := by norm_num
    rw [hd]
    simp only [Bool.false_eq_true, if_false]
    exact mul_neg_of_pos_of_neg hρ (by linarith)
  · have hd : (decide ((-1:ℝ) = -1)) = true := by norm_num
    rw [hd]
    simp only [if_true]
    exact mul_pos hρ (by linarith)

theorem sign_of_onSide (D : Dissection N) {Q Y : Plane} {ρ : ℝ} (hρ : 0 < ρ) (eps : ℝ) (heps : eps = 1 ∨ eps = -1)
    {i : Fin N} {m : Fin 3} (h : OnSide D (decide (eps = -1)) Q (Q + ρ • (Y - Q)) i m) :
    eps * cross (Y - Q) ((D.tile i).pts m - Q) < 0 := by
  unfold OnSide at h
  rw [crX_scale] at h
  rcases heps with rfl | rfl
  · have hd : (decide ((1:ℝ) = -1)) = false := by norm_num
    rw [hd] at h
    simp only [Bool.false_eq_true, if_false] at h
    have : cross (Y - Q) ((D.tile i).pts m - Q) < 0 := by
      by_contra h'; push Not at h'; nlinarith [mul_nonneg hρ.le h']
    linarith
  · have hd : (decide ((-1:ℝ) = -1)) = true := by norm_num
    rw [hd] at h
    simp only [if_true] at h
    have : 0 < cross (Y - Q) ((D.tile i).pts m - Q) := (mul_pos_iff_of_pos_left hρ).mp h
    linarith

theorem hgf_scaled {Q Y : Plane} {ρ : ℝ} (hρ : 0 < ρ) (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ)
    (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) :
    ∀ y, g y = g0 + (eps / ρ) * cross (Q + ρ • (Y - Q) - Q) (y - Q) := by
  intro y
  rw [hgf, add_sub_cancel_left]
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  field_simp

theorem hgf_neg {Q Y : Plane} (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ)
    (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) :
    ∀ y, (-g) y = -g0 + (-eps) * cross (Y - Q) (y - Q) := by
  intro y; simp only [LinearMap.neg_apply, hgf]; ring

/-- Chain edge inside `[Q, R]` : `Supp` and `OnSide`. -/
theorem chain_onSide (D : Dissection N) {Q Y : Plane} {ρ : ℝ} (hρ : 0 < ρ) (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ) (hg : g ≠ 0)
    (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) (heps : eps = 1 ∨ eps = -1) {e : Fin N × Fin 3}
    (he : e ∈ D.lineChain g g0) (hsub : (D.tile e.1).edge e.2 ⊆ segment ℝ Q (Q + ρ • (Y - Q))) :
    Supp D Q (Q + ρ • (Y - Q)) e.1 (e.2 + 2) ∧ OnSide D (decide (eps = -1)) Q (Q + ρ • (Y - Q)) e.1 (e.2 + 2) :=
  ⟨(chain_supp D g g0 (eps / ρ) hg (hgf_scaled hρ g g0 eps hgf) he hsub).1, chain_sign D hρ g g0 eps hg hgf heps he⟩

/-- Converse: `Supp` + `OnSide` give the chain edge `(i, m+1)` inside `[Q, R]`. -/
theorem onSide_chain (D : Dissection N) {Q Y : Plane} {ρ : ℝ} (hρ : 0 < ρ) (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ)
    (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) (heps : eps = 1 ∨ eps = -1)
    (hline : ∀ y ∈ segment ℝ Q (Q + ρ • (Y - Q)), g y = g0) {i : Fin N} {m : Fin 3}
    (hS : Supp D Q (Q + ρ • (Y - Q)) i m) (hO : OnSide D (decide (eps = -1)) Q (Q + ρ • (Y - Q)) i m) :
    (i, m + 1) ∈ D.lineChain g g0 ∧ (D.tile i).edge (m + 1) ⊆ segment ℝ Q (Q + ρ • (Y - Q)) := by
  have hs := sign_of_onSide D hρ eps heps hO
  have hsg : (eps / ρ) * crX Q (Q + ρ • (Y - Q)) ((D.tile i).pts m) < 0 := by
    rw [crX_scale]
    have : eps / ρ * (ρ * cross (Y - Q) ((D.tile i).pts m - Q)) = eps * cross (Y - Q) ((D.tile i).pts m - Q) := by
      field_simp
    rw [this]; exact hs
  exact supp_chain D g g0 (eps / ρ) (hgf_scaled hρ g g0 eps hgf) (hline Q (left_mem_segment _ _ _)) hS hsg hline

end Erdos634.Draft.BeesonL82

#print axioms Erdos634.Draft.BeesonL82.chain_onSide
#print axioms Erdos634.Draft.BeesonL82.onSide_chain
