-- Draft/LaczFormalDCG19Ear59.lean -- STEP E4: winding number zero near a weakly-leftmost boundary-free point (`windP_zero_near`) and on a whole boundary-free open ear triangle (`windP_zero_openTri`),
--   the winding analogues of `par_zero_near` / `par_zero_openTri` (Ear10/11); here for an arbitrary vertex loop `f : Fin n → Plane`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear58
import Erdos634.Draft.LaczFormalDCG19Ear13

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (wind windP edgeSetP wind_zero_of_ray wind_const_segment)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

theorem isCompact_edgeSetP {n : ℕ} [NeZero n] (f : Fin n → Plane) : IsCompact (edgeSetP f) := by
  unfold edgeSetP
  exact isCompact_iUnion (fun i => isCompact_seg _ _)

theorem windP_zero_near {n : ℕ} [NeZero n] (f : Fin n → Plane) (v : Plane) (hv : v ∉ edgeSetP f)
    (hl : ∀ q ∈ edgeSetP f, v 0 ≤ q 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ z : Plane, dist z v < δ → windP f z = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isCompact_edgeSetP f).isClosed.isOpen_compl v hv
  refine ⟨ε, hε, fun z hz => ?_⟩
  unfold windP
  apply wind_zero_of_ray (fun i => tC (f i)) (tC z) (-1) (by norm_num)
  intro t ht hmem
  set y : Plane := Erdos634.Draft.LaczFormal.WN.toC.symm (tC z + (t : ℂ) * (-1)) with hy
  have hyE : y ∈ edgeSetP f := by
    rw [Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff, hy, LinearIsometryEquiv.apply_symm_apply]; exact hmem
  have e : tC y = tC z + (t : ℂ) * (-1) := by rw [hy, LinearIsometryEquiv.apply_symm_apply]
  have hy0 : y 0 = z 0 - t := by
    have e0 := congrArg Complex.re e
    simp only [toC_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at e0
    norm_num at e0; linarith
  have hy1 : y 1 = z 1 := by
    have e0 := congrArg Complex.im e
    simp only [toC_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at e0
    norm_num at e0; linarith
  have hyv := hl y hyE
  have hd : dist y v ≤ dist z v := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    simp only [Fin.sum_univ_two, hy0, hy1, Real.dist_eq, sq_abs]
    nlinarith [ht]
  exact hball (show y ∈ Metric.ball v ε from lt_of_le_of_lt hd hz) hyE

theorem windP_zero_openTri {n : ℕ} [NeZero n] (f : Fin n → Plane) (u v w : Plane) (hA : 0 < oriP u v w)
    (hv : v ∉ edgeSetP f) (hl : ∀ q ∈ edgeSetP f, v 0 ≤ q 0) (hdis : ∀ q ∈ edgeSetP f, q ∉ openTri u v w) :
    ∀ x ∈ openTri u v w, windP f x = 0 := by
  obtain ⟨δ, hδ, hz⟩ := windP_zero_near f v hv hl
  obtain ⟨z, hzT, hzd⟩ := openTri_near u v w hA δ hδ
  intro x hx
  have : windP f x = windP f z := by
    unfold windP
    apply wind_const_segment
    intro y hy hyE
    obtain ⟨y', rfl⟩ := Erdos634.Draft.LaczFormal.WN.toC.surjective y
    have hy' : y' ∈ segment ℝ x z := (Erdos634.Draft.LaczFormal.WN.mem_segment_toC _ _ _).mpr hy
    rw [segment_eq_image'] at hy'
    obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := hy'
    exact hdis _ ((Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff _ _).mpr hyE) (openTri_seg u v w x z hx hzT s s0 s1)
  rw [this]; exact hz z hzd

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.windP_zero_openTri
