import Erdos634.Draft.FBGGaWit
import Erdos634.Draft.L32Fan3B

/-!
# Wk105B: DCG 48 (2012), Lemma 4.2 -- PARTIAL witness: every hypothesis of `Wk30L42.lemma42_poly_print` EXCEPT `HasFansC` (2026-12-01)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: the mathematics is Miklos Laczkovich's (DCG 48 (2012), Section 4, the graph Gamma_a, Lemma 4.2).  The four lower tiles are those of `FBGGaWit` (2026-11-16).

**THIS IS NOT A WITNESS for Lemma 4.2.**  The region is not convex (`not_convex_region`), `HasFansC` is neither proved nor refuted for it, and the tiling is not claimed to be regular at
every point.  It shows that `idx`, `hidx`, `hidxA`, `NotComb`, the `Gamma_a` edge `X -> H` and the normality of `H` are simultaneously satisfiable.
Five congruent right triangles with sides `sqrt 2`, `1`, `sqrt 3`: the four tiles of `FBGGaWit.D` and the half-turn image `t3` of `t1` (completing the rectangle `[0, sqrt 2] x [0, 1]`).
At `H = (sqrt 2, 0)` there is exactly one corner of each of the three types, and `H` lies inside a side of the tile `s2`.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk105B

open Erdos634.Draft.LaczFormal.RG.FBGGa

theorem d5 : det3 r2 0 0 1 r2 1 ≠ 0 := by unfold det3; nlinarith [r2pos]
noncomputable def t3 : Tri := mkTri r2 0 0 1 r2 1 d5
theorem pts_t3 : t3.pts 0 = mkPt r2 0 ∧ t3.pts 1 = mkPt 0 1 ∧ t3.pts 2 = mkPt r2 1 := ⟨rfl, rfl, rfl⟩

theorem cong_t3 : t3.Congruent t1 := by
  refine Erdos634.SssCongruent.congruent_of_dist_three ?_ ?_ ?_ <;> simp only [pts_t1, pts_t3] <;>
    refine dsq _ _ _ _ _ _ _ _ ?_ <;> nlinarith [r2sq]

theorem t3_x : ∀ k, t3.pts k 0 ≤ r2 ∧ 0 ≤ t3.pts k 0 := by
  intro k; fin_cases k <;> simp [t3, mkTri, mkPt_zero] <;> linarith [r2pos]
theorem t3_y : ∀ k, 0 ≤ t3.pts k 1 := by
  intro k; fin_cases k <;> simp [t3, mkTri, mkPt_one] <;> linarith [r2pos]

/-- Separation of two triangles by the line `x + sqrt 2 * y = sqrt 2`. -/
theorem sep_hyp : Disjoint (interior t1.carrier) (interior t3.carrier) := by
  have mk : ∀ (T : Tri) (k : Fin 3), True := fun _ _ => trivial
  have hconv : ∀ c : ℝ, Convex ℝ {x : Plane | x 0 + r2 * x 1 ≤ c} := by
    intro c x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg ha (sub_nonneg.2 hx), mul_nonneg hb (sub_nonneg.2 hy)]
  have hconv' : ∀ c : ℝ, Convex ℝ {x : Plane | c ≤ x 0 + r2 * x 1} := by
    intro c x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg ha (sub_nonneg.2 hx), mul_nonneg hb (sub_nonneg.2 hy)]
  have h1 : t1.carrier ⊆ {x : Plane | x 0 + r2 * x 1 ≤ r2} := by
    refine convexHull_min ?_ (hconv r2)
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [t1, mkTri, mkPt_zero, mkPt_one] <;> linarith [r2pos]
  have h3 : t3.carrier ⊆ {x : Plane | r2 ≤ x 0 + r2 * x 1} := by
    refine convexHull_min ?_ (hconv' r2)
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [t3, mkTri, mkPt_zero, mkPt_one] <;> linarith [r2pos]
  rw [Set.disjoint_left]
  intro x hxA hxB
  have e1 := h1 (interior_subset hxA)
  have e3 := h3 (interior_subset hxB)
  simp only [Set.mem_setOf_eq] at e1 e3
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxA
  let z : Plane := x + (ε / 2) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hz : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : z - x = (ε / 2) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by simp only [z]; abel
    rw [e, norm_smul]
    simp [abs_of_pos hε]
    linarith
  have := h1 (interior_subset (hball hz))
  simp [z] at this
  linarith

noncomputable def D : CongruentRegionDissection 5 where
  region := ⋃ i, (![t1, t2, s1, s2, t3] i).carrier
  tile := ![t1, t2, s1, s2, t3]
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
    have p51 : Disjoint (interior t1.carrier) (interior t3.carrier) := sep_hyp
    have p52 : Disjoint (interior t3.carrier) (interior t2.carrier) :=
      sep_coord _ _ 0 r2 (carrier_le t3 0 r2 fun k => (t3_x k).1) (carrier_ge t2 0 r2 fun k => (t2_x k).2)
    have p53 : Disjoint (interior s1.carrier) (interior t3.carrier) :=
      sep_coord _ _ 1 0 (carrier_le s1 1 0 s1_y) (carrier_ge t3 1 0 t3_y)
    have p54 : Disjoint (interior s2.carrier) (interior t3.carrier) :=
      sep_coord _ _ 1 0 (carrier_le s2 1 0 s2_y) (carrier_ge t3 1 0 t3_y)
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
      | exact p51
      | exact p51.symm
      | exact p52
      | exact p52.symm
      | exact p53
      | exact p53.symm
      | exact p54
      | exact p54.symm
  model := t1
  tiles_congruent := by
    intro i
    fin_cases i
    · exact Tri.Congruent.refl _
    · exact cong_t2
    · exact cong_s1
    · exact cong_s2
    · exact cong_t3

/-- The three side lengths of every tile agree with those of the model, label by label. -/
theorem tile_sides (i : Fin 5) :
    dist ((D.tile i).pts 0) ((D.tile i).pts 1) = dist (t1.pts 0) (t1.pts 1) ∧
    dist ((D.tile i).pts 1) ((D.tile i).pts 2) = dist (t1.pts 1) (t1.pts 2) ∧
    dist ((D.tile i).pts 2) ((D.tile i).pts 0) = dist (t1.pts 2) (t1.pts 0) := by
  fin_cases i
  · exact ⟨rfl, rfl, rfl⟩
  · show dist (t2.pts 0) (t2.pts 1) = _ ∧ dist (t2.pts 1) (t2.pts 2) = _ ∧ dist (t2.pts 2) (t2.pts 0) = _
    simp only [pts_t1, pts_t2]
    refine ⟨?_, ?_, ?_⟩ <;> refine dsq _ _ _ _ _ _ _ _ ?_ <;> nlinarith [r2sq]
  · show dist (s1.pts 0) (s1.pts 1) = _ ∧ dist (s1.pts 1) (s1.pts 2) = _ ∧ dist (s1.pts 2) (s1.pts 0) = _
    simp only [pts_t1, pts_s1]
    refine ⟨?_, ?_, ?_⟩ <;> refine dsq _ _ _ _ _ _ _ _ ?_ <;> nlinarith [r2sq]
  · show dist (s2.pts 0) (s2.pts 1) = _ ∧ dist (s2.pts 1) (s2.pts 2) = _ ∧ dist (s2.pts 2) (s2.pts 0) = _
    simp only [pts_t1, pts_s2]
    refine ⟨?_, ?_, ?_⟩ <;> refine dsq _ _ _ _ _ _ _ _ ?_ <;> nlinarith [r2sq]
  · show dist (t3.pts 0) (t3.pts 1) = _ ∧ dist (t3.pts 1) (t3.pts 2) = _ ∧ dist (t3.pts 2) (t3.pts 0) = _
    simp only [pts_t1, pts_t3]
    refine ⟨?_, ?_, ?_⟩ <;> refine dsq _ _ _ _ _ _ _ _ ?_ <;> nlinarith [r2sq]

def idx : Fin 5 → Equiv.Perm (Fin 3) := fun _ => 1

theorem hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')) := by
  intro i k k'
  show dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (t1.pts k) (t1.pts k')
  obtain ⟨h01, h12, h20⟩ := tile_sides i
  fin_cases k <;> fin_cases k' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dist_self] <;>
    first
    | exact h01
    | exact h12
    | exact h20
    | (rw [dist_comm, h01, dist_comm])
    | (rw [dist_comm, h12, dist_comm])
    | (rw [dist_comm, h20, dist_comm])

theorem hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v := by
  intro i v
  obtain ⟨h01, h12, h20⟩ := tile_sides i
  exact Erdos634.Draft.L32Fan3.angleAt_eq_of_dists t1 (D.tile i) h01.symm h12.symm h20.symm v

theorem slen_eq (t : Fin 3) : slen D t = slen FBGGa.D t := rfl

theorem notComb : NotComb (slen D 0) (slen D 1) (slen D 2) := FBGGa.notComb

/-! ### the `Gamma_a` edge -/

theorem x_ge : ∀ (i : Fin 5) (k : Fin 3), 0 ≤ (D.tile i).pts k 0 := by
  intro i k
  fin_cases i
  · exact (t1_x k).2
  · exact le_trans r2pos.le (t2_x k).2
  · exact (s1_x k).2
  · exact le_trans zero_le_one (s2_x k).2
  · exact (t3_x k).2

theorem x_le : ∀ (i : Fin 5) (k : Fin 3), (D.tile i).pts k 0 ≤ r2 + 1 := by
  intro i k
  fin_cases i
  · exact le_trans (t1_x k).1 (by linarith [r2pos])
  · exact (t2_x k).1
  · exact le_trans (s1_x k).1 (by linarith [r2gt1])
  · exact (s2_x k).1
  · exact le_trans (t3_x k).1 (by linarith [r2pos])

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

theorem ga_edge : GaEdge D.toRegionDissection (slen D 0) (mkPt 0 0) (mkPt r2 0) := by
  have s1' : TriStep (D.toRegionDissection.tile 0) dd (mkPt 0 0) (mkPt r2 0) := FBGGa.step_t1
  have s2' : TriStep (D.toRegionDissection.tile 1) dd (mkPt r2 0) (mkPt (r2 + 1) 0) := FBGGa.step_t2
  have s3' : TriStep (D.toRegionDissection.tile 2) (neg2 dd) (mkPt 1 0) (mkPt 0 0) := FBGGa.step_s1
  have s4' : TriStep (D.toRegionDissection.tile 3) (neg2 dd) (mkPt (r2 + 1) 0) (mkPt 1 0) := FBGGa.step_s2
  have da : dist (mkPt 0 0) (mkPt r2 0) = slen D 0 := FBGGa.dist_a
  have h0 : slen D 0 = r2 := FBGGa.slen0
  have hne1 : dist (mkPt r2 0) (mkPt (r2 + 1) 0) ≠ slen D 0 := by
    rw [FBGGa.dist_b1, h0]; exact ne_of_lt r2gt1
  have hne2 : dist (mkPt 0 0) (mkPt 1 0) ≠ slen D 0 := by
    rw [FBGGa.dist_b2, h0]; exact ne_of_lt r2gt1
  refine ⟨dd, mkPt (r2 + 1) 0, [(0, mkPt 0 0, mkPt r2 0), (1, mkPt r2 0, mkPt (r2 + 1) 0)],
    [(2, mkPt 0 0, mkPt 1 0), (3, mkPt 1 0, mkPt (r2 + 1) 0)], dd_ne, noBack,
    WalkT.cons s1' (WalkT.cons s2' (WalkT.nil _)), WalkR.cons s3' (WalkR.cons s4' (WalkR.nil _)),
    by simp, by simp, noStep1, noStep2, Or.inl ⟨⟨[(0, mkPt 0 0, mkPt r2 0)], (1, mkPt r2 0, mkPt (r2 + 1) 0), [], by simp, by simp, ?_, hne1, rfl⟩, ?_⟩⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact da
  · intro e he
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he
    exact hne2

/-! ### the vertex `H` is normal: one corner of each type -/

theorem mk_ne {a b c d : ℝ} (h : a ≠ c ∨ b ≠ d) : mkPt a b ≠ mkPt c d := by
  intro e
  have h0 := congrArg (fun p : Plane => p 0) e
  have h1 := congrArg (fun p : Plane => p 1) e
  simp only [mkPt_zero, mkPt_one] at h0 h1
  rcases h with h | h
  exacts [h h0, h h1]

/-- Which corners sit at `H`. -/
theorem at_H (i : Fin 5) (k : Fin 3) : (D.tile i).pts k = mkPt r2 0 ↔ (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 2) ∨ (i = 4 ∧ k = 0) := by
  have h1 := r2gt1
  have h0 := r2pos
  have n0 : (0 : ℝ) ≠ r2 := h0.ne
  have n1 : (1 : ℝ) ≠ r2 := h1.ne
  have n2 : r2 + 1 ≠ r2 := by linarith
  have m1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have mr : r2 ≠ 0 := h0.ne'
  have mnr : -r2 ≠ 0 := neg_ne_zero.mpr mr
  have mn1 : (-1 : ℝ) ≠ 0 := by norm_num
  constructor
  · intro h
    fin_cases i <;> fin_cases k
    · exact absurd h (mk_ne (a := 0) (b := 1) (Or.inl n0))
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd h (mk_ne (a := 0) (b := 0) (Or.inl n0))
    · exact absurd h (mk_ne (a := r2 + 1) (b := 0) (Or.inl n2))
    · exact absurd h (mk_ne (a := r2) (b := r2) (Or.inr mr))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd h (mk_ne (a := 1) (b := 0) (Or.inl n1))
    · exact absurd h (mk_ne (a := 0) (b := -r2) (Or.inl n0))
    · exact absurd h (mk_ne (a := 0) (b := 0) (Or.inl n0))
    · exact absurd h (mk_ne (a := 1) (b := -1) (Or.inl n1))
    · exact absurd h (mk_ne (a := r2 + 1) (b := 0) (Or.inl n2))
    · exact absurd h (mk_ne (a := 1) (b := 0) (Or.inl n1))
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact absurd h (mk_ne (a := 0) (b := 1) (Or.inl n0))
    · exact absurd h (mk_ne (a := r2) (b := 1) (Or.inr m1))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

theorem cnt_H (l : Fin 3) : cnt D idx (mkPt r2 0) l = 1 := by
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨((![4, 0, 1] : Fin 3 → Fin 5) l, l), ?_⟩
  ext ⟨i, k⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq, at_H]
  show ((i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 2) ∨ (i = 4 ∧ k = 0)) ∧ k = l ↔ i = (![4, 0, 1] : Fin 3 → Fin 5) l ∧ k = l
  revert i k l
  decide

/-- The region is NOT convex: this is not the printed setting. -/
theorem not_convex_region : ¬ Convex ℝ D.region := by
  intro hc
  have h0 := r2pos
  have h1 := r2gt1
  have m1 : (mkPt 0 1 : Plane) ∈ D.region := by
    refine Set.mem_iUnion.mpr ⟨(0 : Fin 5), ?_⟩
    exact subset_convexHull ℝ (Set.range t1.pts) ⟨0, rfl⟩
  have m2 : (mkPt r2 r2 : Plane) ∈ D.region := by
    refine Set.mem_iUnion.mpr ⟨(1 : Fin 5), ?_⟩
    exact subset_convexHull ℝ (Set.range t2.pts) ⟨1, rfl⟩
  have hm := hc m1 m2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  set z : Plane := (1 / 2 : ℝ) • (mkPt 0 1 : Plane) + (1 / 2 : ℝ) • (mkPt r2 r2 : Plane) with hz
  have z0 : z 0 = r2 / 2 := by
    simp only [hz, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; ring
  have z1 : z 1 = (1 + r2) / 2 := by
    simp only [hz, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]; ring
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
  have t1_top : ∀ k, t1.pts k 1 ≤ 1 := by
    intro k; fin_cases k <;> simp [t1, mkTri, mkPt_one]
  have t3_top : ∀ k, t3.pts k 1 ≤ 1 := by
    intro k; fin_cases k <;> simp [t3, mkTri, mkPt_one]
  fin_cases i
  · have := carrier_le t1 1 1 t1_top z hi; rw [z1] at this; linarith
  · have := carrier_ge t2 0 r2 (fun k => (t2_x k).2) z hi; rw [z0] at this; linarith
  · have := carrier_le s1 1 0 s1_y z hi; rw [z1] at this; linarith
  · have := carrier_le s2 1 0 s2_y z hi; rw [z1] at this; linarith
  · have := carrier_le t3 1 1 t3_top z hi; rw [z1] at this; linarith

/-- **PARTIAL witness** (not a witness): all hypotheses of `Wk30L42.lemma42_poly_print` except the instance `HasFansC`, on a NON-CONVEX five-tile region. -/
theorem lemma42_partial_witness :
    ∃ (E : CongruentRegionDissection 5) (jdx : Fin 5 → Equiv.Perm (Fin 3)) (X H : Plane),
      (∀ i k k', dist ((E.tile i).pts k) ((E.tile i).pts k') = dist (E.model.pts (jdx i k)) (E.model.pts (jdx i k'))) ∧
      (∀ i v, E.model.angleAt (jdx i v) = (E.tile i).angleAt v) ∧
      NotComb (slen E 0) (slen E 1) (slen E 2) ∧
      GaEdge E.toRegionDissection (slen E 0) X H ∧
      (cnt E jdx H 0 = cnt E jdx H 1 ∧ cnt E jdx H 0 = cnt E jdx H 2) ∧
      ¬ Convex ℝ E.region :=
  ⟨D, idx, mkPt 0 0, mkPt r2 0, hidx, hidxA, notComb, ga_edge, by rw [cnt_H, cnt_H, cnt_H]; exact ⟨rfl, rfl⟩, not_convex_region⟩

end Wk105B
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Wk105B.lemma42_partial_witness
