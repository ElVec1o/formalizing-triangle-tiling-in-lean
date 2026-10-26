import Mathlib
import Erdos634.Draft.BRPFOwn4i
import Erdos634.Draft.BRPFOwn4d
import Erdos634.Draft.BRPFOwn4e
import Erdos634.Draft.BeesonRowL30
import Erdos634.Draft.BeesonRosu37b1

/-!
# BRPFOwn4j: sides of the isosceles-beta triangle with their end tiles, and the corner tile contradiction  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 30(D), Lemma 34, Theorem 37 last paragraph), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
* `x_zero_base`, `x_zero_leg`: the `a` count of a side decomposition with `k <= z` is `0` (Lemma 30(D); `leg_p1_zero`).
* `side_counts_printed`: printed Lemma 34 on a side `[u, v]` of the target (any orientation) with the end tiles (`SideEnd2`) at both ends.
* (`corner_cards`, `corner_contra` and `unique_beta_tile` are in `BRPFOwn4k`, not here.)
-/

open scoped Classical
open Erdos634.Geometry Erdos634.BaseBetaTargetCoord Erdos634.Draft.SideRun

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem x_zero_base (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (x y z : ℕ)
    (h : (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 =
      (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) (hz : k ≤ z) : x = 0 := by
  have hZ : (x : ℤ) * ((k : ℤ) * m) + y * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + z * (k : ℤ) ^ 2 =
      (m : ℤ) * (((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + 2 * (k : ℤ) ^ 2) := by
    have : (((x : ℤ) * ((k : ℤ) * m) + y * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + z * (k : ℤ) ^ 2 : ℤ) : ℝ) =
        (((m : ℤ) * (((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + 2 * (k : ℤ) ^ 2) : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast this
  have hcz : IsCoprime (m : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hco
  obtain ⟨a1, -, -⟩ := Erdos634.BeesonRowL30.lemma30_D (k := (k : ℤ)) (m := (m : ℤ)) (by exact_mod_cast hm)
    (by exact_mod_cast hmk) hcz (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast hz) hZ
  exact_mod_cast a1

theorem x_zero_leg (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (x y z : ℕ)
    (h : (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 3)
    (hz : k ≤ z) : x = 0 := by
  have hZ : (x : ℤ) * ((k : ℤ) * m) + y * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + z * (k : ℤ) ^ 2 = (k : ℤ) * (k : ℤ) ^ 2 := by
    have : (((x : ℤ) * ((k : ℤ) * m) + y * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + z * (k : ℤ) ^ 2 : ℤ) : ℝ) =
        (((k : ℤ) * (k : ℤ) ^ 2 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast this
  have := Erdos634.BeesonRosu37b1.leg_p1_zero (k := (k : ℤ)) (m := (m : ℤ)) (by exact_mod_cast hm)
    (by exact_mod_cast hmk) (Int.natCast_nonneg _) (Int.natCast_nonneg _) hZ (by exact_mod_cast hz)
  exact_mod_cast this

theorem endE_of_endW (D : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ) {V d : Plane}
    (hV : V = P0 + L • e) (hd : d = -e) (H : L34EndW D k m V d) : L34EndE D k m P0 e L := by
  subst hV
  subst hd
  intro i₀ E W hHV hdist hE hα
  apply H i₀ E W hHV hdist ?_ hα
  rw [hE, smul_neg, sub_eq_add_neg]

/-- one oriented side `[a, b]` of the target, `b = a + L e`, target to the left, printed end hypotheses at both ends -/
theorem side_counts_oriented (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (D₀ : CongruentDissection N)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hnoγ : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    {a b : Fin 3} {e : Plane} {L : ℝ} (he : ‖e‖ = 1) (hL : 0 < L) (hb : D₀.target.pts b = D₀.target.pts a + L • e)
    (hnorth : ∀ y ∈ D₀.target.carrier, 0 ≤ cross e (y - D₀.target.pts a))
    (hEa : L34EndW D₀ k m (D₀.target.pts a) e) (hEb : L34EndW D₀ k m (D₀.target.pts b) (-e)) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = L ∧ k ≤ z ∧
      SideEnd2 D₀ k m (D₀.target.pts a) e x y z ∧ SideEnd2 D₀ k m (D₀.target.pts b) (-e) x y z := by
  have := printedL34_counts_ends2 D₀ k m (D₀.target.pts a) e L hm hmk hco hMod (alphaT_irr m k hm hmk) hnoγ he ⟨a, rfl⟩
    (by rw [← hb]; exact ⟨b, rfl⟩) hL hnorth hEa (endE_of_endW D₀ k m _ e L hb rfl hEb)
  rw [← hb] at this
  exact this

theorem dir_eq {P Q e : Plane} {L : ℝ} (hL : 0 < L) (h : Q = P + L • e) : e = (1 / L) • (Q - P) := by
  rw [h, add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hL.ne', one_smul]

/-- **printed Lemma 34 on a side `[u, v]` of the target**, either orientation, with the end tiles -/
theorem side_counts_printed (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (D₀ : CongruentDissection N)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hnoγ : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    {u v w : Fin 3} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hEu : L34EndW D₀ k m (D₀.target.pts u) ((1 / dist (D₀.target.pts u) (D₀.target.pts v)) • (D₀.target.pts v - D₀.target.pts u)))
    (hEv : L34EndW D₀ k m (D₀.target.pts v) ((1 / dist (D₀.target.pts v) (D₀.target.pts u)) • (D₀.target.pts u - D₀.target.pts v))) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 =
        dist (D₀.target.pts u) (D₀.target.pts v) ∧ k ≤ z ∧
      SideEnd2 D₀ k m (D₀.target.pts u) ((1 / dist (D₀.target.pts u) (D₀.target.pts v)) • (D₀.target.pts v - D₀.target.pts u)) x y z ∧
      SideEnd2 D₀ k m (D₀.target.pts v) ((1 / dist (D₀.target.pts v) (D₀.target.pts u)) • (D₀.target.pts u - D₀.target.pts v)) x y z := by
  obtain ⟨u', v', huv', e, he, hv, hnorth⟩ := side_orient D₀.target u v w huv huw hvw
  have hL : 0 < dist (D₀.target.pts u) (D₀.target.pts v) := dist_pos.2 (fun h => huv (D₀.target.indep.injective h))
  have hL' : 0 < dist (D₀.target.pts v) (D₀.target.pts u) := by rw [dist_comm]; exact hL
  rcases huv' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
  · -- u' = u, v' = v
    rw [hu'] at hv hnorth
    rw [hv'] at hv
    set L := dist (D₀.target.pts u) (D₀.target.pts v) with hLd
    have hv1 : D₀.target.pts v = D₀.target.pts u + L • e := hv
    have e1 : (1 / L) • (D₀.target.pts v - D₀.target.pts u) = e := (dir_eq hL hv1).symm
    have e2 : (1 / dist (D₀.target.pts v) (D₀.target.pts u)) • (D₀.target.pts u - D₀.target.pts v) = -e := by
      rw [dist_comm, ← hLd, hv1, sub_add_cancel_left, smul_neg, smul_smul, one_div,
        inv_mul_cancel₀ hL.ne', one_smul]
    rw [e1] at hEu ⊢
    rw [e2] at hEv ⊢
    exact side_counts_oriented k m hm hmk hco D₀ hMod hnoγ he hL hv1 hnorth hEu hEv
  · -- u' = v, v' = u
    rw [hu'] at hv hnorth
    rw [hv'] at hv
    set L := dist (D₀.target.pts v) (D₀.target.pts u) with hLd
    have hv1 : D₀.target.pts u = D₀.target.pts v + L • e := hv
    have e1 : (1 / L) • (D₀.target.pts u - D₀.target.pts v) = e := (dir_eq hL' hv1).symm
    have e2 : (1 / dist (D₀.target.pts u) (D₀.target.pts v)) • (D₀.target.pts v - D₀.target.pts u) = -e := by
      rw [dist_comm, ← hLd, hv1, sub_add_cancel_left, smul_neg, smul_smul, one_div,
        inv_mul_cancel₀ hL'.ne', one_smul]
    rw [e1] at hEv
    rw [e2] at hEu
    obtain ⟨x, y, z, hs, hz, S1, S2⟩ := side_counts_oriented k m hm hmk hco D₀ hMod hnoγ he hL' hv1 hnorth hEv hEu
    refine ⟨x, y, z, ?_, hz, ?_, ?_⟩
    · rw [dist_comm]; exact hs
    · rw [e2]; exact S2
    · rw [e1]; exact S1

end Erdos634.Draft.BRPFW4
