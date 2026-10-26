import Mathlib
import Erdos634.Draft.BeesonFan9Geom
import Erdos634.Draft.BeesonMap28c

/-!
# BRPF B: Beeson-Rosu Lemma 36 with hypotheses (i)-(iii) of Lemma 31 DERIVED

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 24, 31, 36, Theorem 29), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`BeesonFan9.lemma36_geom` took gamma > pi/2, alpha/beta irrational and "no tile has its gamma angle at an end of the side" as hypotheses.  Here they are derived
from `3 alpha + 2 beta = pi`, `alpha not in Q pi` and the shape (beta, beta, 3 alpha) of the target:
* (i) gamma > pi/2: linear arithmetic; (ii) `BeesonRow2.lemma38_arith`; (iii) `BeesonMap22a.lemma24_real` (Lemma 24), needing "target not similar to the tile",
  derived from the shape.
REMAINING extra hypothesis relative to the print: `K M < K^2 - M^2` (a < b), see PRINTED_ISSUES / PAPER_MAP.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.Draft.BeesonFan9

namespace Erdos634.Draft.BRPFB

variable {N : ℕ}

theorem not_similar_isoB (D : CongruentDissection N) (h3 : 3 * mA D 0 + 2 * mA D 1 = Real.pi)
    (H1 : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi) (j0 : Fin 3)
    (hj : ∀ j, j ≠ j0 → tA D j = mA D 1) :
    ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ m, tA D m = mA D (σ m) := by
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hsum := mA_sum D
  have h01 : mA D 0 ≠ mA D 1 := by
    intro h; apply H1; exact ⟨1 / 5, by push_cast; linarith⟩
  have h12 : mA D 1 ≠ mA D 2 := by intro h; linarith
  have h02 : mA D 0 ≠ mA D 2 := by intro h; linarith
  have hinj : Function.Injective (mA D) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; simp_all) | skip
  rintro ⟨σ, hσ⟩
  obtain ⟨m, m', hm, hm', hmm⟩ : ∃ m m' : Fin 3, m ≠ j0 ∧ m' ≠ j0 ∧ m ≠ m' := by
    fin_cases j0
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have e1 := hσ m
  have e2 := hσ m'
  rw [hj m hm] at e1
  rw [hj m' hm'] at e2
  have := hinj (e1.symm.trans e2)
  exact hmm (σ.injective this)

theorem no_gamma (D : CongruentDissection N) (h3 : 3 * mA D 0 + 2 * mA D 1 = Real.pi)
    (H1 : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi)
    (hns : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ m, tA D m = mA D (σ m)) (k : Fin 3) (i : Fin N)
    (h : (D.tile i).localAngle (D.target.pts k) = mA D 2) : False := by
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hsum := mA_sum D
  have hpi := Real.pi_pos
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) (D.target.pts k) with ⟨j, hj, hv⟩ | h2 | h1 | h0
  · exact lemma24_real D h3 H1 hns k i j hj.symm (by rw [← hv]; exact h)
  · linarith
  · linarith
  · linarith

theorem lemma36_v3 (hN : 0 < N) (D : CongruentDissection N) (s : Fin 3) {K M : ℤ} {lam : ℝ}
    (h3 : 3 * mA D 0 + 2 * mA D 1 = Real.pi) (H1 : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi)
    (j0 : Fin 3) (hj : ∀ j, j ≠ j0 → tA D j = mA D 1)
    (hM : 0 < M) (hMK : M < K) (hcop : IsCoprime M K) (hlam : 0 < lam) (hkm : K * M < K ^ 2 - M ^ 2)
    (hA : dist (D.model.pts 1) (D.model.pts 2) = lam * ((K : ℝ) * M))
    (hB : dist (D.model.pts 0) (D.model.pts 2) = lam * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2))
    (hC : dist (D.model.pts 0) (D.model.pts 1) = lam * (K : ℝ) ^ 2)
    (hL : dist (D.target.pts s) (D.target.pts (s + 1)) = lam * (K : ℝ) ^ 3) :
    ∀ e, OnSide D s e → elen D e ≠ dist (D.model.pts 0) (D.model.pts 2) := by
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hsum := mA_sum D
  have hns := not_similar_isoB D h3 H1 j0 hj
  refine lemma36_geom hN D s hM hMK hcop hlam hkm hA hB hC hL (by linarith)
    (Erdos634.BeesonRow2.lemma38_arith (mA D 0) (mA D 1) h3 hβ H1).2 ?_ ?_
  · intro i h
    exact no_gamma D h3 H1 hns s i h
  · intro i h
    exact no_gamma D h3 H1 hns (s + 1) i h

end Erdos634.Draft.BRPFB

#print axioms Erdos634.Draft.BRPFB.lemma36_v3
