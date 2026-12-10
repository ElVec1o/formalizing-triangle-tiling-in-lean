import Mathlib
import Erdos634.Draft.Wk71C
import Erdos634.Draft.LaczFormalL22Trap2

/-!
# Wk71D: Lemma 2.2 (ii), first case, labelled: `trap_case1_LD` (item 15e, atom G3)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2 (ii), Fig. 1; Discrete Comput. Geom. 48 (2012) 334-335), Beeson, Beeson-Zhang, Zhang; `LaczL22.trap_case1` (this project): the cover, the
disjointness and the rational algebra are the existing lemmas `trap_cover`, `trap_disj`, `trap_alg1`; only the tile layer is rebuilt in the labelled form.

`trap_case1_LD`: if `D c < W a`, the chart trapezoid `trapSet tau` (`tau = tTau a b c W D`, corners `A, B = A + w, C = A + tau w + d, D' = A + d`) is a `CLD R` with the defect `[B = X] - [C = X]`:
the parallelogram `A F E' D'` (zero defect), the triangle `F B E'` (vertices labelled `F:1, B:0, E':2`, defect `[B] - [E']`) and the triangle `E' B C` (`E':0, B:1, C:2`, defect `[E'] - [C]`).
Witness and control: `Wk71H` (`trap_case1_LD` is consumed by the statements there); the case split `D c < W a` is the hypothesis `hcase`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58 Erdos634.LaczL22 Erdos634.Realizable Erdos634.Draft.Wk71

namespace Erdos634.Draft.Wk71

theorem chart_pt (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (x y : ℝ) :
    chartEquiv A w d h (mkPt x y) = A + x • w + y • d := by
  rw [chartEquiv_apply]; simp

theorem cld_chart_union {R : RTri} {A w d : Plane} {h : w 0 * d 1 - w 1 * d 0 ≠ 0} {S U : Set Plane} {d1 d2 : Plane → ℤ}
    (h1 : CLD R (chartEquiv A w d h '' S) d1) (h2 : CLD R (chartEquiv A w d h '' U) d2)
    (hd : Disjoint (interior S) (interior U)) : CLD R (chartEquiv A w d h '' (S ∪ U)) (fun X => d1 X + d2 X) := by
  rw [Set.image_union]
  exact CLD.union h1 h2 (disjoint_interior_image _ hd)

/-- **Lemma 2.2 (ii), first case, labelled.** -/
theorem trap_case1_LD (R : RTri) (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (W Dd : ℚ)
    (hW : 0 < W) (hD : 0 < Dd) (hw : inner ℝ w w = (W : ℝ) ^ 2) (hd : inner ℝ d d = (Dd : ℝ) ^ 2)
    (hwd : inner ℝ w d = (W : ℝ) * Dd * (R.cos1 : ℝ)) (hcase : Dd * R.c < W * R.a) :
    CLD R (chartEquiv A w d h '' trapSet ((tTau R.a R.b R.c W Dd : ℚ) : ℝ))
      (dd (A + w) (A + ((tTau R.a R.b R.c W Dd : ℚ) : ℝ) • w + d)) := by
  obtain ⟨hτ, i2, i3, i4, i5, i6, i7⟩ := trap_alg1 R.a R.b R.c W Dd R.pa R.pb R.pc hW hD
  have ha := R.pa
  have hb := R.pb
  have hc := R.pc
  set f : ℚ := tF R.a R.c W Dd with hfdef
  set e : ℚ := tE R.a R.b R.c W Dd with hedef
  set τ : ℚ := tTau R.a R.b R.c W Dd with hτdef
  set k1 : ℚ := tK1 R.a Dd with hk1def
  set k2 : ℚ := tK2 R.a R.b R.c Dd with hk2def
  set g : ℚ := tG R.a R.b R.c W Dd with hgdef
  have hf1 : f < 1 := by
    have : 0 < Dd * R.c / (R.a * W) := by positivity
    rw [hfdef, tF]; linarith
  have hf0 : 0 < f := by
    have : Dd * R.c / (R.a * W) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    rw [hfdef, tF]; linarith
  have he : 0 < e := by rw [hedef, tE]; positivity
  have hk1 : 0 < k1 := by rw [hk1def, tK1]; positivity
  have hk2 : 0 < k2 := by rw [hk2def, tK2]; positivity
  have hgR : (g : ℝ) = (W : ℝ) * Dd * (R.cos1 : ℝ) := by
    rw [hgdef, tG, RTri.cos1]; push_cast; ring
  have hwd' : inner ℝ w d = (g : ℝ) := by rw [hgR]; exact hwd
  have hF1 : (f : ℝ) < 1 := by exact_mod_cast hf1
  have hF0 : (0 : ℝ) < f := by exact_mod_cast hf0
  have hE : (0 : ℝ) < e := by exact_mod_cast he
  have hτR : ((τ : ℚ) : ℝ) = (f : ℝ) + (e : ℝ) := by exact_mod_cast hτ
  have hset : trapSet ((τ : ℚ) : ℝ) =
      (Erdos634.LaczL22.rectSet 0 f 0 1 ∪ (triFBE f hF1).carrier) ∪ (triEBC f e hE).carrier := by
    rw [hτR]; exact trap_cover (f : ℝ) (e : ℝ) hF0 hF1 hE
  obtain ⟨d1, d2⟩ := trap_disj (f : ℝ) (e : ℝ) hF0 hF1 hE
  have cast_eq : ∀ {x y : ℚ}, x = y → (x : ℝ) = (y : ℝ) := fun h => by rw [h]
  rw [hset]
  -- the three pieces
  have c1 : CLD R (chartEquiv A w d h '' Erdos634.LaczL22.rectSet 0 f 0 1) (fun _ => 0) := by
    have hr := cld_chart_rect R A w d h W Dd hW hD hw hd hwd 0 0 f 1 hf0 one_pos
    simp only [Rat.cast_zero, zero_add, Rat.cast_one] at hr
    exact hr
  have c2 : CLD R (chartEquiv A w d h '' (triFBE f hF1).carrier) (dd (A + w) (A + (f : ℝ) • w + d)) := by
    unfold triFBE
    have s0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have s1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have s2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    refine CLD.congr_d (cld_chart_tile R A w d h W Dd hw hd g hwd' (f : ℝ) 0 1 0 (f : ℝ) 1 _ (Equiv.swap 0 1) k1 hk1
      ?_ ?_ ?_ 1 2 s1 s2) (fun X => ?_)
    · rw [s0, s1, dist_comm (R.Δ.pts 1) (R.Δ.pts 0), R.hc]
      have := congrArg (Rat.cast : ℚ → ℝ) i2; push_cast at this; linear_combination this
    · rw [s1, s2, dist_comm (R.Δ.pts 0) (R.Δ.pts 2), R.hb]
      have := congrArg (Rat.cast : ℚ → ℝ) i3; push_cast at this; linear_combination this
    · rw [s2, s0, dist_comm (R.Δ.pts 2) (R.Δ.pts 1), R.ha]
      have := congrArg (Rat.cast : ℚ → ℝ) i4; push_cast at this; linear_combination this
    · show dd (chartEquiv A w d h (mkPt 1 0)) (chartEquiv A w d h (mkPt (f : ℝ) 1)) X = _
      rw [chart_pt, chart_pt]
      simp
  have c3 : CLD R (chartEquiv A w d h '' (triEBC f e hE).carrier)
      (dd (A + (f : ℝ) • w + d) (A + ((f : ℝ) + e) • w + d)) := by
    unfold triEBC
    rw [hτ] at i6 i7
    refine CLD.congr_d (cld_chart_tile R A w d h W Dd hw hd g hwd' (f : ℝ) 1 1 0 ((f : ℝ) + e) 1 _ (Equiv.refl _) k2 hk2
      ?_ ?_ ?_ 0 2 rfl rfl) (fun X => ?_)
    · simp only [Equiv.refl_apply, R.hc]
      have := congrArg (Rat.cast : ℚ → ℝ) i5; push_cast at this; linear_combination this
    · simp only [Equiv.refl_apply, R.ha]
      have := congrArg (Rat.cast : ℚ → ℝ) i6; push_cast at this; linear_combination this
    · simp only [Equiv.refl_apply, R.hb]
      have := congrArg (Rat.cast : ℚ → ℝ) i7; push_cast at this; linear_combination this
    · show dd (chartEquiv A w d h (mkPt (f : ℝ) 1)) (chartEquiv A w d h (mkPt ((f : ℝ) + e) 1)) X = _
      rw [chart_pt, chart_pt]
      simp
  have c12 := cld_chart_union c1 c2 d1
  have c123 := cld_chart_union c12 c3 d2
  refine CLD.congr_d c123 (fun X => ?_)
  rw [hτR]
  unfold dd
  push_cast
  ring

#print axioms Erdos634.Draft.Wk71.trap_case1_LD

end Erdos634.Draft.Wk71
