import Mathlib
import Erdos634.Draft.Wk71F
import Erdos634.Draft.LaczFormalL22Iso

/-!
# Wk71G: Lemma 2.2 (iii), labelled: the isosceles trapezoid has ZERO defect (item 15e, atom G5)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2 (iii), Fig. 2; Discrete Comput. Geom. 48 (2012) 334-335: "It is easy to check that the tiling obtained this way is regular"),
Beeson, Beeson-Zhang, Zhang; `LaczL22.iso_case1`, `trap_iii` (this project).

* `iso_case1_LD`: first case `D a < W c` of the isosceles trapezoid (chart `trapSet tauI`): the triangle `E B C` (labels `E:2, B:1, C:0`, defect `[C] - [E]`) and the trapezoid `A E C D` of type (ii)
  (`trap_ii_LD` on the chart `(A, eps w, d)`, defect `[E] - [C]`) cancel: the whole is a `CLD R` with the defect `0`.
* `trap_iii_LD`: all cases (strips, each of defect `0`).
The cancellation `[C] - [E] + [E] - [C]` is INSIDE one trapezoid; this is the print's "easy to check" (SUBATOM of item 15d, section 2).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58 Erdos634.LaczL22 Erdos634.Realizable Erdos634.Draft.Wk71

namespace Erdos634.Draft.Wk71

/-- **Lemma 2.2 (iii), first case, labelled.** -/
theorem iso_case1_LD (R : RTri) (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (W Dd : ℚ)
    (hW : 0 < W) (hD : 0 < Dd) (hw : inner ℝ w w = (W : ℝ) ^ 2) (hd : inner ℝ d d = (Dd : ℝ) ^ 2)
    (hwd : inner ℝ w d = (W : ℝ) * Dd * (R.cos1 : ℝ)) (hcase : Dd * R.a < W * R.c)
    (hτpos : 0 < tTauI R.a R.b R.c W Dd) :
    CLD R (chartEquiv A w d h '' trapSet ((tTauI R.a R.b R.c W Dd : ℚ) : ℝ)) (fun _ => 0) := by
  have ha := R.pa
  have hb := R.pb
  have hc := R.pc
  have hεne : R.c * W - Dd * R.a ≠ 0 := by nlinarith
  obtain ⟨i1, i2, i3, i4⟩ := trap_alg3 R.a R.b R.c W Dd ha hb hc hW hD hεne
  set ε : ℚ := tEps R.a R.c W Dd with hεdef
  set τ : ℚ := tTauI R.a R.b R.c W Dd with hτdef
  set k : ℚ := Dd / R.c with hkdef
  set g : ℚ := tG R.a R.b R.c W Dd with hgdef
  have hε1 : ε < 1 := by
    have : 0 < Dd * R.a / (R.c * W) := by positivity
    rw [hεdef, tEps]; linarith
  have hε0 : 0 < ε := by
    have : Dd * R.a / (R.c * W) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    rw [hεdef, tEps]; linarith
  have hk : 0 < k := by rw [hkdef]; positivity
  have hgR : (g : ℝ) = (W : ℝ) * Dd * (R.cos1 : ℝ) := by
    rw [hgdef, tG, RTri.cos1]; push_cast; ring
  have hwd' : inner ℝ w d = (g : ℝ) := by rw [hgR]; exact hwd
  have hε1R : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hε0R : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hτ0R : (0 : ℝ) ≤ τ := by exact_mod_cast hτpos.le
  rw [iso_cover (ε : ℝ) (τ : ℝ) hε0R hε1R hτ0R]
  -- the trapezoid AECD of type (ii)
  have hεW : 0 < ε * W := mul_pos hε0 hW
  have hdet' : ((ε : ℝ) • w) 0 * d 1 - ((ε : ℝ) • w) 1 * d 0 ≠ 0 := by
    have e : ((ε : ℝ) • w) 0 * d 1 - ((ε : ℝ) • w) 1 * d 0 = (ε : ℝ) * (w 0 * d 1 - w 1 * d 0) := by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_ne_zero hε0R.ne' h
  have hw' : inner ℝ ((ε : ℝ) • w) ((ε : ℝ) • w) = ((ε * W : ℚ) : ℝ) ^ 2 := by
    simp only [real_inner_smul_left, real_inner_smul_right, hw]; push_cast; ring
  have hwd'' : inner ℝ ((ε : ℝ) • w) d = ((ε * W : ℚ) : ℝ) * Dd * (R.cos1 : ℝ) := by
    simp only [real_inner_smul_left, real_inner_smul_right, hwd]; push_cast; ring
  set τ' : ℚ := tTau R.a R.b R.c (ε * W) Dd with hτ'def
  have hττ : τ' * ε = τ := i4
  have hτ'pos : 0 < τ' := by
    have : 0 < τ' * ε := by rw [hττ]; exact hτpos
    exact pos_of_mul_pos_left this hε0.le
  have c1 : CLD R (chartEquiv A w d h '' aecSet (ε : ℝ) (τ : ℝ))
      (dd (A + (ε : ℝ) • w) (A + (τ' : ℝ) • ((ε : ℝ) • w) + d)) := by
    have key := trap_ii_LD R A ((ε : ℝ) • w) d hdet' (ε * W) Dd hεW hD hw' hd hwd'' τ' hτ'def hτ'pos
    rw [aec_image A w d h (ε : ℝ) (τ : ℝ) (τ' : ℝ) hε0R (by exact_mod_cast hττ) hdet']
    exact key
  -- the triangle EBC
  have c2 : CLD R (chartEquiv A w d h '' (triEBC3 (ε : ℝ) (τ : ℝ) hε1R).carrier)
      (dd (A + (τ : ℝ) • w + d) (A + (ε : ℝ) • w)) := by
    unfold triEBC3
    have s0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have s1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have s2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    refine CLD.congr_d (cld_chart_tile R A w d h W Dd hw hd g hwd' (ε : ℝ) 0 1 0 (τ : ℝ) 1 _ (Equiv.swap 0 2) k hk
      ?_ ?_ ?_ 2 0 s2 s0) (fun X => ?_)
    · rw [s0, s1, dist_comm (R.Δ.pts 2) (R.Δ.pts 1), R.ha]
      have := congrArg (Rat.cast : ℚ → ℝ) i1; push_cast at this; linear_combination this
    · rw [s1, s2, dist_comm (R.Δ.pts 1) (R.Δ.pts 0), R.hc]
      have := congrArg (Rat.cast : ℚ → ℝ) i2; push_cast at this; linear_combination this
    · rw [s2, s0, dist_comm (R.Δ.pts 0) (R.Δ.pts 2), R.hb]
      have := congrArg (Rat.cast : ℚ → ℝ) i3; push_cast at this; linear_combination this
    · show dd (chartEquiv A w d h (mkPt (τ : ℝ) 1)) (chartEquiv A w d h (mkPt (ε : ℝ) 0)) X = _
      rw [chart_pt, chart_pt]
      simp
  have hu := cld_chart_union c1 c2 (iso_disj (ε : ℝ) (τ : ℝ) hε0R hε1R)
  refine CLD.congr_d hu (fun X => ?_)
  have hpt : A + (τ' : ℝ) • ((ε : ℝ) • w) + d = A + (τ : ℝ) • w + d := by
    have : ((τ' : ℝ)) * (ε : ℝ) = (τ : ℝ) := by exact_mod_cast hττ
    rw [smul_smul, this]
  rw [hpt]
  unfold dd
  ring

/-- **Lemma 2.2 (iii), all cases, labelled: the isosceles trapezoid is a `CLD` of ZERO defect.** -/
theorem trap_iii_LD (R : RTri) (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (W Dd : ℚ)
    (hW : 0 < W) (hD : 0 < Dd) (hw : inner ℝ w w = (W : ℝ) ^ 2) (hd : inner ℝ d d = (Dd : ℝ) ^ 2)
    (hwd : inner ℝ w d = (W : ℝ) * Dd * (R.cos1 : ℝ)) (hτpos : 0 < tTauI R.a R.b R.c W Dd) :
    CLD R (chartEquiv A w d h '' trapSet ((tTauI R.a R.b R.c W Dd : ℚ) : ℝ)) (fun _ => 0) := by
  have ha := R.pa
  have hc := R.pc
  obtain ⟨n, hn, key⟩ := trap_strips_LD R A w d h W Dd hW hD hw hd R.cos1 (R.a / R.c) (by positivity) hwd
    (tTauI R.a R.b R.c)
    (fun W Dd n L hn hL hW hD => tTauI_scale R.a R.b R.c ha hc W Dd hW n L hn hL)
    (fun _ _ _ _ _ => 0)
    (fun A' w' d' h' W' Dd' hW' hD' hw' hd' hwd' hcase' hτ' => by
      refine iso_case1_LD R A' w' d' h' W' Dd' hW' hD' hw' hd' hwd' ?_ hτ'
      have h1 := hcase'
      rw [← mul_div_assoc, div_lt_iff₀ hc] at h1
      exact h1)
    _ rfl hτpos
  refine CLD.congr_d key (fun X => ?_)
  simp

/-- control: the cancellation needs the SAME point `E` in both pieces: `[C] - [E] + [E'] - [C] = 0` fails for `E != E'` (at `X = E`) -/
theorem cancel_needs_same_point (C E E' : Plane) (h : E ≠ E') :
    ¬ ∀ X, dd C E X + dd E' C X = 0 := by
  intro H
  have := H E
  unfold dd ind at this
  classical
  have h1 : (if E' = E then (1 : ℤ) else 0) = 0 := if_neg (Ne.symm h)
  by_cases hC : C = E
  · subst hC
    simp [h1] at this
  · simp [hC, h1] at this

#print axioms Erdos634.Draft.Wk71.iso_case1_LD
#print axioms Erdos634.Draft.Wk71.trap_iii_LD

end Erdos634.Draft.Wk71
