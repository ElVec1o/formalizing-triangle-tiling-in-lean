-- PROMOTED 2026-11-19 (internal notes) from FBG_GaWit_Scratch20261116.lean by plain copy: statements and proofs unchanged; the 'scratch, never imported' wording below is the original header. NOTE/UNAUDITED (internal, one reader). Credit: Beeson, Beeson-Rosu, Laczkovich, Zhang, Paliy as in the original header.
import Erdos634.Draft.LaczFormalRGGa
import Erdos634.Draft.LaczFormalRGCnt
import Erdos634.SssCongruent
import Erdos634.CertCoord

/-!
# FBG_GaWit_Scratch20261116 (scratch, never imported; internal notes AI reader 2026-11-16, the build)
G-U5b-3b / G-NOV13-5: a REAL `GaEdge` on a `CongruentRegionDissection` of four congruent tiles whose side lengths satisfy `NotComb`.
Tile: the right triangle with legs `sqrt 2` and `1` (hypotenuse `sqrt 3`); model labelling `slen 0 = sqrt 2` (a), `slen 1 = 1`, `slen 2 = sqrt 3`, `NotComb (sqrt 2) 1 (sqrt 3)`.
Two rows on the segment from `X = (0,0)` to `Y = (1 + sqrt 2, 0)`: above, tiles with bases `a` then `b` (`L1`), below, tiles with bases `b` then `a` (`L2`); first sides `a` and `b`
(exactly one is `a`), `H = (sqrt 2, 0)` is the end of the `a`-run.  Credit: Laczkovich (DCG 48 (2012), Sect. 4, Gamma_a).  UNAUDITED.
-/
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.LaczFormal.RG
namespace FBGGa

noncomputable def r2 : ℝ := Real.sqrt 2
theorem r2sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem r2pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
theorem r2gt1 : 1 < r2 := by nlinarith [r2sq, r2pos]

theorem sep_coord (A B : Set Plane) (j : Fin 2) (c : ℝ) (hA : ∀ x ∈ A, x j ≤ c) (hB : ∀ x ∈ B, c ≤ x j) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have h1 := hA x (interior_subset hxA)
  have h2 := hB x (interior_subset hxB)
  have hy : x j = c := le_antisymm h1 h2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxA
  let z : Plane := x + (ε / 2) • (EuclideanSpace.single j (1 : ℝ))
  have hz : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : z - x = (ε / 2) • (EuclideanSpace.single j (1 : ℝ)) := by simp only [z]; abel
    rw [e, norm_smul]
    simp [abs_of_pos hε]
    linarith
  have := hA z (interior_subset (hball hz))
  simp [z, hy] at this
  linarith

theorem carrier_le (T : Tri) (j : Fin 2) (c : ℝ) (h : ∀ k, T.pts k j ≤ c) : ∀ x ∈ T.carrier, x j ≤ c := by
  have hs : T.carrier ⊆ {x : Plane | x j ≤ c} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, rfl⟩; exact h k
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg ha (sub_nonneg.2 hx), mul_nonneg hb (sub_nonneg.2 hy)]
  exact fun x hx => hs hx

theorem carrier_ge (T : Tri) (j : Fin 2) (c : ℝ) (h : ∀ k, c ≤ T.pts k j) : ∀ x ∈ T.carrier, c ≤ x j := by
  have hs : T.carrier ⊆ {x : Plane | c ≤ x j} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, rfl⟩; exact h k
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg ha (sub_nonneg.2 hx), mul_nonneg hb (sub_nonneg.2 hy)]
  exact fun x hx => hs hx

/-! ### the four tiles (all labelled so that vertex 2 carries the right angle, `|P1 P2| = sqrt 2`, `|P2 P0| = 1`) -/

theorem d1 : det3 0 1 r2 0 0 0 ≠ 0 := by unfold det3; nlinarith [r2pos]
theorem d2 : det3 (r2 + 1) 0 r2 r2 r2 0 ≠ 0 := by unfold det3; nlinarith [r2pos]
theorem d3 : det3 1 0 0 (-r2) 0 0 ≠ 0 := by unfold det3; nlinarith [r2pos]
theorem d4 : det3 1 (-1) (r2 + 1) 0 1 0 ≠ 0 := by unfold det3; nlinarith [r2pos]

noncomputable def t1 : Tri := mkTri 0 1 r2 0 0 0 d1
noncomputable def t2 : Tri := mkTri (r2 + 1) 0 r2 r2 r2 0 d2
noncomputable def s1 : Tri := mkTri 1 0 0 (-r2) 0 0 d3
noncomputable def s2 : Tri := mkTri 1 (-1) (r2 + 1) 0 1 0 d4

theorem pts_t1 : t1.pts 0 = mkPt 0 1 ∧ t1.pts 1 = mkPt r2 0 ∧ t1.pts 2 = mkPt 0 0 := ⟨rfl, rfl, rfl⟩
theorem pts_t2 : t2.pts 0 = mkPt (r2 + 1) 0 ∧ t2.pts 1 = mkPt r2 r2 ∧ t2.pts 2 = mkPt r2 0 := ⟨rfl, rfl, rfl⟩
theorem pts_s1 : s1.pts 0 = mkPt 1 0 ∧ s1.pts 1 = mkPt 0 (-r2) ∧ s1.pts 2 = mkPt 0 0 := ⟨rfl, rfl, rfl⟩
theorem pts_s2 : s2.pts 0 = mkPt 1 (-1) ∧ s2.pts 1 = mkPt (r2 + 1) 0 ∧ s2.pts 2 = mkPt 1 0 := ⟨rfl, rfl, rfl⟩

theorem dsq (a b c d : ℝ) (a' b' c' d' : ℝ) (h : (a - c) ^ 2 + (b - d) ^ 2 = (a' - c') ^ 2 + (b' - d') ^ 2) :
    dist (mkPt a b) (mkPt c d) = dist (mkPt a' b') (mkPt c' d') :=
  Erdos634.SssCongruent.dist_of_sq (by rw [dist_sq_mkPt, dist_sq_mkPt]; exact h)

theorem cong_t2 : t2.Congruent t1 := by
  refine Erdos634.SssCongruent.congruent_of_dist_three ?_ ?_ ?_ <;> simp only [pts_t1, pts_t2] <;>
    refine dsq _ _ _ _ _ _ _ _ ?_ <;> nlinarith [r2sq]
theorem cong_s1 : s1.Congruent t1 := by
  refine Erdos634.SssCongruent.congruent_of_dist_three ?_ ?_ ?_ <;> simp only [pts_t1, pts_s1] <;>
    refine dsq _ _ _ _ _ _ _ _ ?_ <;> nlinarith [r2sq]
theorem cong_s2 : s2.Congruent t1 := by
  refine Erdos634.SssCongruent.congruent_of_dist_three ?_ ?_ ?_ <;> simp only [pts_t1, pts_s2] <;>
    refine dsq _ _ _ _ _ _ _ _ ?_ <;> nlinarith [r2sq]

/-! ### the dissection -/

theorem t1_x : ∀ k, t1.pts k 0 ≤ r2 ∧ 0 ≤ t1.pts k 0 := by
  intro k; fin_cases k <;> simp [t1, mkTri, mkPt_zero] <;> linarith [r2pos]
theorem t2_x : ∀ k, t2.pts k 0 ≤ r2 + 1 ∧ r2 ≤ t2.pts k 0 := by
  intro k; fin_cases k <;> simp [t2, mkTri, mkPt_zero] <;> linarith [r2pos]
theorem s1_x : ∀ k, s1.pts k 0 ≤ 1 ∧ 0 ≤ s1.pts k 0 := by
  intro k; fin_cases k <;> simp [s1, mkTri, mkPt_zero] <;> linarith [r2pos]
theorem s2_x : ∀ k, s2.pts k 0 ≤ r2 + 1 ∧ 1 ≤ s2.pts k 0 := by
  intro k; fin_cases k <;> simp [s2, mkTri, mkPt_zero] <;> linarith [r2pos]
theorem t1_y : ∀ k, 0 ≤ t1.pts k 1 := by
  intro k; fin_cases k <;> simp [t1, mkTri, mkPt_one] <;> linarith [r2pos]
theorem t2_y : ∀ k, 0 ≤ t2.pts k 1 := by
  intro k; fin_cases k <;> simp [t2, mkTri, mkPt_one] <;> linarith [r2pos]
theorem s1_y : ∀ k, s1.pts k 1 ≤ 0 := by
  intro k; fin_cases k <;> simp [s1, mkTri, mkPt_one] <;> linarith [r2pos]
theorem s2_y : ∀ k, s2.pts k 1 ≤ 0 := by
  intro k; fin_cases k <;> simp [s2, mkTri, mkPt_one] <;> linarith [r2pos]

noncomputable def D : CongruentRegionDissection 4 where
  region := ⋃ i, (![t1, t2, s1, s2] i).carrier
  tile := ![t1, t2, s1, s2]
  covers := rfl
  interiors_disjoint := by
    have p12 : Disjoint (interior t1.carrier) (interior t2.carrier) :=
      sep_coord _ _ 0 r2 (carrier_le t1 0 r2 fun k => (t1_x k).1) (carrier_ge t2 0 r2 fun k => (t2_x k).2)
    have p34 : Disjoint (interior s1.carrier) (interior s2.carrier) :=
      sep_coord _ _ 0 1 (carrier_le s1 0 1 fun k => (s1_x k).1) (carrier_ge s2 0 1 fun k => (s2_x k).2)
    have p13 : Disjoint (interior s1.carrier) (interior t1.carrier) :=
      sep_coord _ _ 1 0 (carrier_le s1 1 0 s1_y) (carrier_ge t1 1 0 t1_y)
    have p14 : Disjoint (interior s2.carrier) (interior t1.carrier) :=
      sep_coord _ _ 1 0 (carrier_le s2 1 0 s2_y) (carrier_ge t1 1 0 t1_y)
    have p23 : Disjoint (interior s1.carrier) (interior t2.carrier) :=
      sep_coord _ _ 1 0 (carrier_le s1 1 0 s1_y) (carrier_ge t2 1 0 t2_y)
    have p24 : Disjoint (interior s2.carrier) (interior t2.carrier) :=
      sep_coord _ _ 1 0 (carrier_le s2 1 0 s2_y) (carrier_ge t2 1 0 t2_y)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact p12
      | exact p12.symm
      | exact p34
      | exact p34.symm
      | exact p13
      | exact p13.symm
      | exact p14
      | exact p14.symm
      | exact p23
      | exact p23.symm
      | exact p24
      | exact p24.symm
  model := t1
  tiles_congruent := by
    intro i
    fin_cases i
    · exact Tri.Congruent.refl _
    · exact cong_t2
    · exact cong_s1
    · exact cong_s2

theorem dmk (a b c d s : ℝ) (hs : 0 ≤ s) (h : (a - c) ^ 2 + (b - d) ^ 2 = s ^ 2) : dist (mkPt a b) (mkPt c d) = s := by
  rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (mkPt a b) (mkPt c d)), dist_sq_mkPt, h, Real.sqrt_sq hs]

theorem slen0 : slen D 0 = r2 := by
  show dist (t1.pts (0 + 1)) (t1.pts (0 + 2)) = r2
  exact dmk _ _ _ _ _ r2pos.le (by nlinarith [r2sq])
theorem slen1 : slen D 1 = 1 := by
  show dist (t1.pts (1 + 1)) (t1.pts (1 + 2)) = 1
  exact dmk _ _ _ _ _ zero_le_one (by norm_num)
theorem slen2 : slen D 2 = Real.sqrt 3 := by
  show dist (t1.pts (2 + 1)) (t1.pts (2 + 2)) = Real.sqrt 3
  exact dmk _ _ _ _ _ (Real.sqrt_nonneg 3) (by rw [Real.sq_sqrt (by norm_num)]; nlinarith [r2sq])

/-! ### NotComb -/

theorem notComb : NotComb (slen D 0) (slen D 1) (slen D 2) := by
  rw [slen0, slen1, slen2]
  intro r p q hr h
  have h2 : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have h6 : Irrational (Real.sqrt 6) := by
    have := (irrational_sqrt_natCast_iff (n := 6)).mpr (by
      rintro ⟨k, hk⟩
      have : k < 3 := by nlinarith
      interval_cases k <;> omega)
    simpa using this
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  by_cases hp : p = 0
  · subst hp
    have hq : q ≠ 0 := by
      rintro rfl
      have h0 : (r : ℝ) * r2 = 0 := by simpa using h
      exact absurd h0 (mul_pos hr' r2pos).ne'
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    apply h6
    refine ⟨(2 * r : ℚ) / q, ?_⟩
    have h66 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    push_cast
    rw [h66]
    field_simp
    have h' : (r : ℝ) * r2 = q * Real.sqrt 3 := by simpa using h
    have : (r : ℝ) * (Real.sqrt 2 * Real.sqrt 2) = q * Real.sqrt 3 * Real.sqrt 2 := by
      have := congrArg (· * Real.sqrt 2) h'
      simp only [r2] at this ⊢
      linarith
    have e : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [e] at this
    linarith
  · have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    apply h2
    refine ⟨((2 * r ^ 2 + p ^ 2 - 3 * q ^ 2 : ℚ)) / (2 * r * p), ?_⟩
    have h' : (r : ℝ) * Real.sqrt 2 = p + q * Real.sqrt 3 := by simpa [r2] using h
    have key : (r : ℝ) ^ 2 * 2 - 2 * r * p * Real.sqrt 2 + (p : ℝ) ^ 2 = 3 * (q : ℝ) ^ 2 := by
      have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have := congrArg (fun x => x ^ 2) (show (r : ℝ) * Real.sqrt 2 - p = q * Real.sqrt 3 by linarith)
      simp only [mul_pow] at this
      nlinarith [this, e2, s3]
    push_cast
    field_simp
    linarith

/-! ### the GaEdge -/

theorem x_ge : ∀ (i : Fin 4) (k : Fin 3), 0 ≤ (D.tile i).pts k 0 := by
  intro i k
  fin_cases i
  · exact (t1_x k).2
  · exact le_trans r2pos.le (t2_x k).2
  · exact (s1_x k).2
  · exact le_trans zero_le_one (s2_x k).2

theorem x_le : ∀ (i : Fin 4) (k : Fin 3), (D.tile i).pts k 0 ≤ r2 + 1 := by
  intro i k
  fin_cases i
  · exact le_trans (t1_x k).1 (by linarith [r2pos])
  · exact (t2_x k).1
  · exact le_trans (s1_x k).1 (by linarith [r2gt1])
  · exact (s2_x k).1

def dd : V2 := (1, 0)

theorem dd_ne : dd ≠ 0 := by
  intro h; have := congrArg Prod.fst h; norm_num [dd] at this

theorem noBack : NoBack D.toRegionDissection dd (mkPt 0 0) := by
  constructor
  · intro i A B σ hs hσ0 hσ1 hX
    obtain ⟨kk, f, g, hk, hf, -, -, -, hpar, -⟩ := hs
    have hA := x_ge i kk
    have hB := x_ge i f
    rw [hk] at hA; rw [hf] at hB
    have h1 := hpar.2
    simp only [dt, toV2, dd, PiLp.sub_apply] at h1
    have e := congrArg (fun p : Plane => p 0) hX
    simp only [mkPt_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e
    nlinarith
  · intro i A B σ hs hσ0 hσ1 hX
    obtain ⟨kk, f, g, hk, hf, -, -, -, hpar, -⟩ := hs
    have hA := x_ge i kk
    have hB := x_ge i f
    rw [hk] at hA; rw [hf] at hB
    have h1 := hpar.2
    simp only [dt, toV2, dd, neg2, PiLp.sub_apply] at h1
    have e := congrArg (fun p : Plane => p 0) hX
    simp only [mkPt_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e
    nlinarith

theorem noStep1 : ∀ i U', ¬ TriStep (D.toRegionDissection.tile i) dd (mkPt (r2 + 1) 0) U' := by
  intro i U' hs
  obtain ⟨kk, f, g, hk, hf, -, -, -, hpar, -⟩ := hs
  have hB := x_le i f
  rw [hf] at hB
  have h1 := hpar.2
  simp only [dt, toV2, dd, PiLp.sub_apply, mkPt_zero] at h1
  nlinarith

theorem noStep2 : ∀ i U', ¬ TriStep (D.toRegionDissection.tile i) (neg2 dd) U' (mkPt (r2 + 1) 0) := by
  intro i U' hs
  obtain ⟨kk, f, g, hk, hf, -, -, -, hpar, -⟩ := hs
  have hA := x_le i kk
  rw [hk] at hA
  have h1 := hpar.2
  simp only [dt, toV2, dd, neg2, PiLp.sub_apply, mkPt_zero] at h1
  nlinarith

theorem step_t1 : TriStep (D.toRegionDissection.tile 0) dd (mkPt 0 0) (mkPt r2 0) := by
  refine ⟨2, 1, 0, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
  · norm_num [Par, crs, dt, dd, toV2, mkPt]; exact r2pos
  · show 0 < crs dd (toV2 (t1.pts 0 - mkPt 0 0))
    rw [pts_t1.1]; norm_num [crs, dd, toV2, mkPt]

theorem step_t2 : TriStep (D.toRegionDissection.tile 1) dd (mkPt r2 0) (mkPt (r2 + 1) 0) := by
  refine ⟨2, 0, 1, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
  · norm_num [Par, crs, dt, dd, toV2, mkPt]
  · show 0 < crs dd (toV2 (t2.pts 1 - mkPt r2 0))
    rw [pts_t2.2.1]; norm_num [crs, dd, toV2, mkPt]; exact r2pos

theorem step_s1 : TriStep (D.toRegionDissection.tile 2) (neg2 dd) (mkPt 1 0) (mkPt 0 0) := by
  refine ⟨0, 2, 1, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
  · norm_num [Par, crs, dt, dd, neg2, toV2, mkPt]
  · show 0 < crs (neg2 dd) (toV2 (s1.pts 1 - mkPt 1 0))
    rw [pts_s1.2.1]; norm_num [crs, dd, neg2, toV2, mkPt]; exact r2pos

theorem step_s2 : TriStep (D.toRegionDissection.tile 3) (neg2 dd) (mkPt (r2 + 1) 0) (mkPt 1 0) := by
  refine ⟨1, 2, 0, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
  · norm_num [Par, crs, dt, dd, neg2, toV2, mkPt]; exact r2pos
  · show 0 < crs (neg2 dd) (toV2 (s2.pts 0 - mkPt (r2 + 1) 0))
    rw [pts_s2.1]; norm_num [crs, dd, neg2, toV2, mkPt]

theorem dist_a : dist (mkPt 0 0) (mkPt r2 0) = slen D 0 := by
  rw [slen0]; exact dmk _ _ _ _ _ r2pos.le (by nlinarith [r2sq])

theorem dist_b1 : dist (mkPt r2 0) (mkPt (r2 + 1) 0) = 1 :=
  dmk _ _ _ _ _ zero_le_one (by norm_num)

theorem dist_b2 : dist (mkPt 0 0) (mkPt 1 0) = 1 :=
  dmk _ _ _ _ _ zero_le_one (by norm_num)

theorem ga_edge : GaEdge D.toRegionDissection (slen D 0) (mkPt 0 0) (mkPt r2 0) := by
  have hne1 : dist (mkPt r2 0) (mkPt (r2 + 1) 0) ≠ slen D 0 := by
    rw [dist_b1, slen0]; exact ne_of_lt r2gt1
  have hne2 : dist (mkPt 0 0) (mkPt 1 0) ≠ slen D 0 := by
    rw [dist_b2, slen0]; exact ne_of_lt r2gt1
  refine ⟨dd, mkPt (r2 + 1) 0, [(0, mkPt 0 0, mkPt r2 0), (1, mkPt r2 0, mkPt (r2 + 1) 0)],
    [(2, mkPt 0 0, mkPt 1 0), (3, mkPt 1 0, mkPt (r2 + 1) 0)], dd_ne, noBack,
    WalkT.cons step_t1 (WalkT.cons step_t2 (WalkT.nil _)), WalkR.cons step_s1 (WalkR.cons step_s2 (WalkR.nil _)),
    by simp, by simp, noStep1, noStep2, Or.inl ⟨⟨[(0, mkPt 0 0, mkPt r2 0)], (1, mkPt r2 0, mkPt (r2 + 1) 0), [], by simp, by simp, ?_, hne1, rfl⟩, ?_⟩⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact dist_a
  · intro e he
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he
    exact hne2

end FBGGa
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.FBGGa.D
#print axioms Erdos634.Draft.LaczFormal.RG.FBGGa.notComb
#print axioms Erdos634.Draft.LaczFormal.RG.FBGGa.ga_edge
