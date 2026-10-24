import Mathlib
import Erdos634.Draft.LaczFormalDM140T51h1
import Erdos634.Draft.LaczFormal23ZA
import Erdos634.Draft.LaczFormalL22Grid

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, ingredient E1: doubling a right triangle to a rectangle (part h4)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990) Thm 23; DM 140 (1995) Thm 5.1, case p = 4), Beeson-Zhang.

A right triangle `T` (right angle at `P = T.pts k`, legs `u = A - P`, `w = B - P`) together with its image under the point reflection
`z -> A + B - z` is the rectangle `pgramSet P u w`, the two have disjoint interiors, and the point reflection preserves corner angles.
So a `SimRD` of `T` doubles to a `SimilarRegionDissection` of the rectangle, and `L23ZA.thm23_similar` applies.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement Erdos634.CertCoord
open Erdos634.Laczkovich.L1990Z (simE mapTriA mapTriA_carrier mapRA angleAt_mapTriA)
open Erdos634.Draft.LaczFormal.Thm21 (pgramSet)

namespace Erdos634.Draft.LaczFormal.T51h4

variable {N : ℕ}

/-- the point reflection `z ↦ S - z` -/
noncomputable def rho (S : Plane) : Plane ≃ᵃ[ℝ] Plane := simE (LinearIsometryEquiv.neg ℝ) 1 one_ne_zero S

theorem rho_apply (S z : Plane) : rho S z = S - z := by
  simp [rho, Erdos634.Laczkovich.L1990Z.simE_apply, sub_eq_add_neg]

theorem rho_ang (S : Plane) (T : Tri) (k : Fin 3) : (mapTriA (rho S) T).angleAt k = T.angleAt k :=
  angleAt_mapTriA (LinearIsometryEquiv.neg ℝ) 1 one_pos S T k

theorem pgram_convex (O u w : Plane) : Convex ℝ (pgramSet O u w) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  obtain ⟨s', hs', t', ht', rfl⟩ := hy
  refine ⟨a * s + b * s', ⟨by nlinarith [hs.1, hs'.1], by nlinarith [hs.2, hs'.2]⟩,
    a * t + b * t', ⟨by nlinarith [ht.1, ht'.1], by nlinarith [ht.2, ht'.2]⟩, ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem range_cases (T : Tri) (k : Fin 3) : Set.range T.pts = {T.pts k, T.pts (k + 1), T.pts (k + 2)} := by
  ext x; constructor
  · rintro ⟨j, rfl⟩
    have : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide
    rcases this j k with h | h | h <;> simp [h]
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem carrier_sub_pgram (T : Tri) (k : Fin 3) :
    T.carrier ⊆ pgramSet (T.pts k) (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) := by
  unfold Tri.carrier
  refine convexHull_min ?_ (pgram_convex _ _ _)
  rw [range_cases T k]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩

theorem small_mem_carrier (T : Tri) (k : Fin 3) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    T.pts k + s • (T.pts (k + 1) - T.pts k) + t • (T.pts (k + 2) - T.pts k) ∈ T.carrier := by
  have hmem := (convex_convexHull ℝ (Set.range T.pts)).sum_mem (t := Finset.univ)
    (w := ![1 - s - t, s, t]) (z := ![T.pts k, T.pts (k + 1), T.pts (k + 2)])
    (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
    (by
      intro i _
      apply subset_convexHull ℝ
      fin_cases i
      · exact ⟨k, rfl⟩
      · exact ⟨k + 1, rfl⟩
      · exact ⟨k + 2, rfl⟩)
  convert hmem using 1
  simp only [Fin.sum_univ_three]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  simp
  ring

/-- the rectangle is the triangle plus its point reflection -/
theorem carrier_union_rho (T : Tri) (k : Fin 3) :
    T.carrier ∪ (rho (T.pts (k + 1) + T.pts (k + 2))) '' T.carrier =
      pgramSet (T.pts k) (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) := by
  set P := T.pts k with hP
  set A := T.pts (k + 1) with hA
  set B := T.pts (k + 2) with hB
  apply Set.Subset.antisymm
  · intro z hz
    rcases hz with hz | ⟨y, hy, rfl⟩
    · exact carrier_sub_pgram T k hz
    · obtain ⟨s, hs, t, ht, rfl⟩ := carrier_sub_pgram T k hy
      refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [rho_apply]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      ring
  · rintro z ⟨s, hs, t, ht, rfl⟩
    by_cases hst : s + t ≤ 1
    · left; exact small_mem_carrier T k s t hs.1 ht.1 hst
    · right
      refine ⟨P + (1 - s) • (A - P) + (1 - t) • (B - P), small_mem_carrier T k (1 - s) (1 - t) (by linarith [hs.2])
        (by linarith [ht.2]) (by linarith), ?_⟩
      rw [rho_apply]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      ring


theorem pts_ne (T : Tri) (i j : Fin 3) (h : i ≠ j) : T.pts i ≠ T.pts j := fun h' => h (T.indep.injective h')

/-- The triangle and its point reflection through the midpoint of the side `A B` have disjoint interiors. -/
theorem disjoint_rho (T : Tri) (k : Fin 3) :
    Disjoint (interior T.carrier) (interior ((rho (T.pts (k + 1) + T.pts (k + 2))) '' T.carrier)) := by
  set P := T.pts k with hP
  set A := T.pts (k + 1) with hA
  set B := T.pts (k + 2) with hB
  have hAB : A ≠ B := pts_ne T _ _ (by fin_cases k <;> decide)
  have hd : (B 0 - A 0) ≠ 0 ∨ (B 1 - A 1) ≠ 0 := by
    by_contra h
    push Not at h
    apply hAB
    ext i; fin_cases i
    · show A 0 = B 0; linarith [h.1]
    · show A 1 = B 1; linarith [h.2]
  obtain ⟨ε, hε, hεP⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧
      ε * (-(B 1 - A 1) * P 0 + (B 0 - A 0) * P 1 + ((B 1 - A 1) * A 0 - (B 0 - A 0) * A 1)) ≤ 0 := by
    by_cases h : (-(B 1 - A 1) * P 0 + (B 0 - A 0) * P 1 + ((B 1 - A 1) * A 0 - (B 0 - A 0) * A 1)) ≤ 0
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by push Not at h; linarith⟩
  have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
  let f := Erdos634.LaczL22.coordFun (ε * (-(B 1 - A 1))) (ε * (B 0 - A 0))
    (ε * ((B 1 - A 1) * A 0 - (B 0 - A 0) * A 1))
  have hf : f.linear ≠ 0 := by
    apply Erdos634.LaczL22.coordFun_linear_ne_zero
    rcases hd with h | h
    · right; exact mul_ne_zero hε0 h
    · left; exact mul_ne_zero hε0 (neg_ne_zero.mpr h)
  have hfpts : ∀ j, f (T.pts j) ≤ 0 := by
    intro j
    have : T.pts j ∈ Set.range T.pts := ⟨j, rfl⟩
    rw [range_cases T k] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h <;> rw [h]
    · simp only [f, Erdos634.LaczL22.coordFun_apply]; linarith
    · simp only [f, Erdos634.LaczL22.coordFun_apply]; nlinarith
    · simp only [f, Erdos634.LaczL22.coordFun_apply]; nlinarith
  have := Erdos634.LaczL22.sep_tri (T := T) (U := mapTriA (rho (A + B)) T) f hf 0 hfpts (by
    intro j
    show 0 ≤ f (rho (A + B) (T.pts j))
    rw [rho_apply]
    have := hfpts j
    simp only [f, Erdos634.LaczL22.coordFun_apply] at this ⊢
    simp only [PiLp.sub_apply, PiLp.add_apply]
    nlinarith)
  rwa [mapTriA_carrier] at this

/-- **Doubling.**  A `SimRD` together with its point-reflected copy is a `SimilarRegionDissection` of the union. -/
noncomputable def doubleSRD (D : SimRD N) (S : Plane)
    (hdisj : Disjoint (interior D.region) (interior ((rho S) '' D.region))) :
    Erdos634.Laczkovich.L23Y.SimilarRegionDissection (N + N) where
  toRegionDissection := unionRegion D.toRegionDissection (mapRA (rho S) D.toRegionDissection) hdisj
  model := D.model
  tiles_similar := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      obtain ⟨σ, hσ⟩ := D.angles_match j
      refine ⟨σ, fun v => ?_⟩
      show (Fin.append D.tile (fun i => mapTriA (rho S) (D.tile i)) (Fin.castAdd N j)).angleAt v = _
      rw [Fin.append_left]
      exact (hσ v).symm
    | right j =>
      obtain ⟨σ, hσ⟩ := D.angles_match j
      refine ⟨σ, fun v => ?_⟩
      show (Fin.append D.tile (fun i => mapTriA (rho S) (D.tile i)) (Fin.natAdd N j)).angleAt v = _
      rw [Fin.append_right, rho_ang]
      exact (hσ v).symm

end Erdos634.Draft.LaczFormal.T51h4
