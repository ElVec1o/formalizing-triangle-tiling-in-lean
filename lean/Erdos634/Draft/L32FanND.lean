import Mathlib
import Erdos634.Draft.L32FanNC

/-!
# DCG 48 (2012) Remark 2.3, general N, part D: the fan as a `PolyTiling m (m+2)`

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3), Beeson-Zhang.  Formalization debt.
-/

namespace Erdos634.Draft.L32FanN

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21

theorem ivt_nat (f : ℕ → ℝ) (h0 : 0 ≤ f 0) : ∀ n : ℕ, 1 ≤ n → f n ≤ 0 → ∃ k < n, 0 ≤ f k ∧ f (k + 1) ≤ 0 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hf
    by_cases hn : f n ≤ 0
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨0, by omega, h0, hf⟩
      · obtain ⟨k, hk, a, b⟩ := ih hpos hn
        exact ⟨k, by omega, a, b⟩
    · push Not at hn
      exact ⟨n, by omega, hn.le, hf⟩

theorem sub_X' (x : Plane) : x - mkPt 0 0 = x := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one]

theorem cross_Xneg (θ : ℝ) (x : Plane) : cross2 (mkPt 0 0 - PtR θ) (x - PtR θ) = - cross2 (PtR θ) x := by
  simp only [cross2, PtR, PiLp.sub_apply, mkPt_zero, mkPt_one]; ring

variable (m : ℕ) (γ : ℝ) (hm : 1 ≤ m) (hg : 0 < γ) (hmg : (m : ℝ) * γ < Real.pi)
include hm hg hmg

theorem gam_lt_pi : γ < Real.pi := by
  have : γ ≤ (m : ℝ) * γ := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  linarith

/-- The `k`-th tile `(P_k, P_{k+1}, X)`. -/
noncomputable def tileF (k : Fin m) : Tri := tileT γ hg (gam_lt_pi m γ hm hg hmg) ((k : ℕ) * γ)

omit hm hg hmg in
theorem cast_succ_mul (k : ℕ) : ((k + 1 : ℕ) : ℝ) * γ = (k : ℝ) * γ + γ := by push_cast; ring

theorem tile_sub_carrier (k : Fin m) :
    (tileF m γ hm hg hmg k).carrier ⊆ (fanPoly m γ hm hg hmg).carrier := by
  show Tri.carrier _ ⊆ _
  unfold Tri.carrier
  unfold tileF
  rw [tileT_pts]
  apply convexHull_min _ (Erdos634.Draft.L32Fan4.carrier_convex _)
  rintro p ⟨i, rfl⟩
  have hk := k.2
  fin_cases i
  · exact vtx_mem m γ hm hg hmg (j := (k : ℕ) + 1) (by omega)
  · have := vtx_mem m γ hm hg hmg (j := (k : ℕ) + 2) (by omega)
    have e : vtx γ ((k : ℕ) + 2) = PtR ((k : ℝ) * γ + γ) := by
      show PtR (((k + 1 : ℕ) : ℝ) * γ) = _
      rw [cast_succ_mul]
    show PtR ((k : ℝ) * γ + γ) ∈ _
    rw [← e]; exact this
  · exact vtx_mem m γ hm hg hmg (j := 0) (by omega)

theorem carrier_sub_tiles : (fanPoly m γ hm hg hmg).carrier ⊆ ⋃ k : Fin m, (tileF m γ hm hg hmg k).carrier := by
  intro x hx
  rw [mem_fan_iff] at hx
  set f : ℕ → ℝ := fun k => cross2 (PtR ((k : ℝ) * γ)) x with hf
  have h0 : 0 ≤ f 0 := by
    have := hx 0 (by omega)
    rw [if_neg (by omega)] at this
    simp only [vtx, PtR_sub_X, sub_X'] at this
    simpa [hf] using this
  have hfm : f m ≤ 0 := by
    have := hx (m + 1) le_rfl
    rw [if_pos rfl] at this
    simp only [vtx] at this
    rw [cross_Xneg] at this
    simp only [hf]
    linarith
  obtain ⟨k, hk, a, b⟩ := ivt_nat f h0 m hm hfm
  have hchord := hx (k + 1) (by omega)
  rw [if_neg (by omega)] at hchord
  simp only [vtx] at hchord
  rw [cast_succ_mul] at hchord
  have hb : cross2 (PtR ((k : ℝ) * γ + γ)) x ≤ 0 := by
    have := b
    simp only [hf, cast_succ_mul] at this
    exact this
  rw [Set.mem_iUnion]
  refine ⟨⟨k, hk⟩, ?_⟩
  exact tile_mem γ hg (gam_lt_pi m γ hm hg hmg) ((k : ℝ) * γ) x a hb (by simpa using hchord)

theorem fan_region : (fanPoly m γ hm hg hmg).carrier = ⋃ k : Fin m, (tileF m γ hm hg hmg k).carrier :=
  Set.Subset.antisymm (carrier_sub_tiles m γ hm hg hmg)
    (Set.iUnion_subset fun k => tile_sub_carrier m γ hm hg hmg k)

theorem disj_lt (k l : Fin m) (hkl : (k : ℕ) < l) :
    Disjoint (interior (tileF m γ hm hg hmg k).carrier) (interior (tileF m γ hm hg hmg l).carrier) := by
  have hγπ := gam_lt_pi m γ hm hg hmg
  apply disj_of_sep _ _ (PtR ((k : ℝ) * γ + γ)) (PtR_ne_zero _)
  · intro x hx
    exact tile_le γ hg hγπ ((k : ℝ) * γ) hx
  · intro x hx
    have hkl' : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast hkl
    have hl : ((l : ℕ) : ℝ) ≤ m := by exact_mod_cast l.2.le
    have hl' : ((l : ℕ) : ℝ) < m := by exact_mod_cast l.2
    refine tile_ge γ hg hγπ ((l : ℕ) * γ) ((k : ℝ) * γ + γ) ?_ ?_ hx
    · nlinarith [mul_nonneg (sub_nonneg.2 hkl') hg.le]
    · have hk0 : (0 : ℝ) ≤ (k : ℕ) := by positivity
      nlinarith [mul_nonneg hk0 hg.le, mul_nonneg (sub_nonneg.2 hl'.le) hg.le]

theorem fan_disjoint : Pairwise fun i j : Fin m =>
    Disjoint (interior (tileF m γ hm hg hmg i).carrier) (interior (tileF m γ hm hg hmg j).carrier) := by
  intro i j hij
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
  · exact disj_lt m γ hm hg hmg i j h
  · exact (disj_lt m γ hm hg hmg j i h).symm

/-! ### Congruence of the tiles -/

omit hm hg hmg in
theorem chord_sq (θ : ℝ) : dist (PtR θ) (PtR (θ + γ)) ^ 2 = 2 - 2 * Real.cos γ := by
  show dist (mkPt (Real.cos θ) (Real.sin θ)) (mkPt (Real.cos (θ + γ)) (Real.sin (θ + γ))) ^ 2 = _
  rw [dist_sq_mkPt, Real.cos_add, Real.sin_add]
  linear_combination (1 + (Real.cos γ ^ 2 + Real.sin γ ^ 2) - 2 * Real.cos γ) * Real.sin_sq_add_cos_sq θ
    + Real.sin_sq_add_cos_sq γ

omit hm hg hmg in
theorem unit_sq (θ : ℝ) : dist (PtR θ) (mkPt 0 0) ^ 2 = 1 := by
  show dist (mkPt (Real.cos θ) (Real.sin θ)) (mkPt 0 0) ^ 2 = _
  rw [dist_sq_mkPt]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem tile_pt0 (θ : ℝ) : (tileT γ hg (gam_lt_pi m γ hm hg hmg) θ).pts 0 = PtR θ := by rw [tileT_pts]; rfl
theorem tile_pt1 (θ : ℝ) : (tileT γ hg (gam_lt_pi m γ hm hg hmg) θ).pts 1 = PtR (θ + γ) := by rw [tileT_pts]; rfl
theorem tile_pt2 (θ : ℝ) : (tileT γ hg (gam_lt_pi m γ hm hg hmg) θ).pts 2 = mkPt 0 0 := by rw [tileT_pts]; rfl

theorem tile_d01 (θ : ℝ) :
    dist ((tileT γ hg (gam_lt_pi m γ hm hg hmg) θ).pts 0) ((tileT γ hg (gam_lt_pi m γ hm hg hmg) θ).pts 1)
      = dist ((tileT γ hg (gam_lt_pi m γ hm hg hmg) 0).pts 0) ((tileT γ hg (gam_lt_pi m γ hm hg hmg) 0).pts 1) := by
  rw [tile_pt0 m γ hm hg hmg, tile_pt1 m γ hm hg hmg, tile_pt0 m γ hm hg hmg, tile_pt1 m γ hm hg hmg]
  apply Erdos634.SssCongruent.dist_of_sq
  rw [chord_sq, chord_sq]

theorem tile_d12 (θ : ℝ) :
    dist ((tileT γ hg (gam_lt_pi m γ hm hg hmg) θ).pts 1) ((tileT γ hg (gam_lt_pi m γ hm hg hmg) θ).pts 2)
      = dist ((tileT γ hg (gam_lt_pi m γ hm hg hmg) 0).pts 1) ((tileT γ hg (gam_lt_pi m γ hm hg hmg) 0).pts 2) := by
  rw [tile_pt1 m γ hm hg hmg, tile_pt2 m γ hm hg hmg, tile_pt1 m γ hm hg hmg, tile_pt2 m γ hm hg hmg]
  apply Erdos634.SssCongruent.dist_of_sq
  rw [unit_sq, unit_sq]

theorem tile_d20 (θ : ℝ) :
    dist ((tileT γ hg (gam_lt_pi m γ hm hg hmg) θ).pts 2) ((tileT γ hg (gam_lt_pi m γ hm hg hmg) θ).pts 0)
      = dist ((tileT γ hg (gam_lt_pi m γ hm hg hmg) 0).pts 2) ((tileT γ hg (gam_lt_pi m γ hm hg hmg) 0).pts 0) := by
  rw [tile_pt2 m γ hm hg hmg, tile_pt0 m γ hm hg hmg, tile_pt2 m γ hm hg hmg, tile_pt0 m γ hm hg hmg,
    dist_comm, dist_comm (mkPt 0 0)]
  apply Erdos634.SssCongruent.dist_of_sq
  rw [unit_sq, unit_sq]

/-- The fan cut into its `m` rotated copies: a `CongruentRegionDissection m` of the polygon. -/
noncomputable def fanCRD : CongruentRegionDissection m where
  region := (fanPoly m γ hm hg hmg).carrier
  tile := tileF m γ hm hg hmg
  covers := (fan_region m γ hm hg hmg).symm
  interiors_disjoint := fan_disjoint m γ hm hg hmg
  model := tileT γ hg (gam_lt_pi m γ hm hg hmg) 0
  tiles_congruent := fun k =>
    Erdos634.SssCongruent.congruent_of_dist_three (tile_d01 m γ hm hg hmg _) (tile_d12 m γ hm hg hmg _)
      (tile_d20 m γ hm hg hmg _)

noncomputable def fanPT : PolyTiling m (m + 2) where
  C := fanCRD m γ hm hg hmg
  P := fanPoly m γ hm hg hmg
  region_eq := rfl

end Erdos634.Draft.L32FanN
