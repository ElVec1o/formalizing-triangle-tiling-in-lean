import Mathlib
import Erdos634.Draft.BRPFOwn4j

/-!
# BRPFOwn4k: the unique beta tile at a beta corner, and the corner contradiction  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 23, Theorem 37 last paragraph: "the tile at A has its beta angle at A, so its a edge must lie on AB or AC"), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
* `unique_beta_tile`: at a corner of angle `beta` with no alpha tile, any two tiles with local angle `beta` there coincide (counts `(0, 1, 0)` from `corner_cards_eq`).
* `corner_contra`: two sides through a corner `A`, whose decompositions have no `a` edge, cannot both end in tiles with `beta` at `A` (the unique corner tile has edges `a` and `c` at `A`; the end edge of an `a`-free side is `c`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.BaseBetaTargetCoord Erdos634.Draft.SideRun

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem unique_beta_tile (D₀ : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    {a0 : Fin 3} (hB : D₀.target.angleAt a0 = betaT m k)
    (hnoA : ∀ i, (D₀.tile i).localAngle (D₀.target.pts a0) ≠ alphaT m k) :
    ∀ t t' : Fin N, (D₀.tile t).localAngle (D₀.target.pts a0) = betaT m k →
      (D₀.tile t').localAngle (D₀.target.pts a0) = betaT m k → t = t' := by
  intro t t' ht ht'
  have hα := alphaT_pos_gen m k hm hmk
  have hβ := betaT_pos_gen m k hm hmk
  have hrel := rel_gen m k
  have hc0 : cornerAngle (D₀.target.pts (a0 + 1)) (D₀.target.pts a0) (D₀.target.pts (a0 + 2)) < Real.pi := by
    have h : D₀.target.angleAt a0 < Real.pi := by rw [hB]; linarith
    exact h
  obtain ⟨p, q, r, hsum, hp, hq, hr, -⟩ := corner_cards_eq D₀ (γ := 2 * alphaT m k + betaT m k) rfl hα hβ hrel
    (alphaT_irr m k hm hmk) (hmodel_gen D₀ m k hm hmk hMod) a0 hc0
  have hcA : cornerAngle (D₀.target.pts (a0 + 1)) (D₀.target.pts a0) (D₀.target.pts (a0 + 2)) = betaT m k := hB
  rw [hcA] at hsum
  have hp0 : p = 0 := by
    rw [hp]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun j _ => hnoA j))
  subst hp0
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact Finset.card_pos.mpr ⟨t, by simp [ht]⟩
  have hsum' : (q : ℝ) * betaT m k + (r : ℝ) * (2 * alphaT m k + betaT m k) = betaT m k := by
    simpa using hsum
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hr0 : r = 0 := by
    by_contra hr0
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
    nlinarith [mul_le_mul_of_nonneg_right hq1r hβ.le, mul_pos (by linarith : (0 : ℝ) < r) hα,
      mul_le_mul_of_nonneg_right h1 hβ.le]
  subst hr0
  have hqe : (q : ℝ) = 1 := by
    rw [Nat.cast_zero, zero_mul, add_zero] at hsum'
    have : ((q : ℝ) - 1) * betaT m k = 0 := by linear_combination hsum'
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hβ.ne'
  have hq1' : q = 1 := by exact_mod_cast hqe
  rw [hq] at hq1'
  exact Finset.card_le_one.mp (le_of_eq hq1') t (by simp [ht]) t' (by simp [ht'])

theorem dist_ray {A d : Plane} (hd : ‖d‖ = 1) {r : ℝ} (hr : 0 ≤ r) : dist A (A + r • d) = r := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hd, mul_one, Real.norm_of_nonneg hr]

theorem corner_contra (D₀ : CongruentDissection N) (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    {A d₁ d₂ : Plane} (h1 : ‖d₁‖ = 1) (h2 : ‖d₂‖ = 1) (hcr : cross d₁ d₂ ≠ 0)
    (hA : A ∈ Set.range D₀.target.pts)
    (hnoA : ∀ i, (D₀.tile i).localAngle A ≠ alphaT m k)
    (hng : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    (huniq : ∀ t t' : Fin N, (D₀.tile t).localAngle A = betaT m k → (D₀.tile t').localAngle A = betaT m k → t = t')
    {y₁ z₁ y₂ z₂ : ℕ} (S₁ : SideEnd2 D₀ k m A d₁ 0 y₁ z₁) (S₂ : SideEnd2 D₀ k m A d₂ 0 y₂ z₂) : False := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hc : ∀ {d : Plane} {y z : ℕ}, SideEnd2 D₀ k m A d 0 y z →
      ∃ (t : Fin N) (W : Plane), HasV D₀ t A (A + ((k : ℝ) ^ 2) • d) W ∧ (D₀.tile t).localAngle A = betaT m k := by
    intro d y z S
    obtain ⟨t, ℓ, W, hV, h⟩ := S
    rcases h with ⟨-, hx, -⟩ | ⟨-, -, hang⟩ | ⟨hℓ, -, hang⟩
    · omega
    · exfalso
      obtain ⟨k0, m0, j0, -, -, -, hk0, -, -⟩ := hV
      rcases hang with hang | hang
      · exact hnoA t hang
      · have := hng t k0 (by rw [hk0]; exact hA)
        rw [hk0, gammaT_gen] at this
        exact this hang
    · rw [hℓ] at hV
      rcases hang with hang | hang
      · exact absurd hang (hnoA t)
      · exact ⟨t, W, hV, hang⟩
  obtain ⟨t1, W1, hV1, hb1⟩ := hc S₁
  obtain ⟨t2, W2, hV2, hb2⟩ := hc S₂
  have ht := huniq t1 t2 hb1 hb2
  subst ht
  obtain ⟨k0, m0, j0, hkm, hkj, hmj, hk0, hm0', hj0⟩ := hV1
  obtain ⟨k1, m1, j1, hkm1, hkj1, hmj1, hk1, hm1, hj1⟩ := hV2
  have hkk : k0 = k1 := (D₀.tile t1).indep.injective (hk0.trans hk1.symm)
  subst hkk
  have hne : A + ((k : ℝ) ^ 2) • d₁ ≠ A + ((k : ℝ) ^ 2) • d₂ := by
    intro hh
    have h3 : ((k : ℝ) ^ 2) • d₁ = ((k : ℝ) ^ 2) • d₂ := add_left_cancel hh
    have h4 : d₁ = d₂ := smul_right_injective _ (by positivity) h3
    apply hcr
    rw [← h4]
    simp [cross]
    ring
  have hm10 : m1 ≠ m0 := by
    intro hh
    apply hne
    rw [← hm0', ← hm1, hh]
  have key : ∀ k m j m' : Fin 3, k ≠ m → k ≠ j → m ≠ j → k ≠ m' → m' ≠ m → m' = j := by decide
  have hmj' : m1 = j0 := key _ _ _ _ hkm hkj hmj hkm1 hm10
  have hbe := beta_edges D₀ m k hm hmk hMod t1 hkm hkj hmj (by rw [hk0]; exact hb1)
  have hW : W1 = A + ((k : ℝ) ^ 2) • d₂ := by rw [← hj0, ← hmj', hm1]
  rw [hk0, hm0', hj0, hW] at hbe
  rw [dist_ray h1 (by positivity), dist_ray h2 (by positivity)] at hbe
  have hne2 : (m : ℝ) * k ≠ (k : ℝ) ^ 2 := by nlinarith
  rcases hbe with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hne2 (by linarith)
  · exact hne2 (by linarith)

end Erdos634.Draft.BRPFW4
