import Mathlib
import Erdos634.EdgeChain
import Erdos634.Draft.SideRunGCornerMirror
import Erdos634.Draft.BeesonRosu37c2
import Erdos634.Draft.BeesonFan9Geom

/-!
# BRPF C+ (instances of printed Lemma 34): the printed hypothesis at the end `B` excludes a mirror tile beside the first tile

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 34 and Theorem 37), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`same_side_clash`: two distinct tiles with a common vertex `A`, each having an edge from `A` along the same ray `A + t d` and third vertices on the same side of that ray, cannot exist
(`Dissection.no_second_tile_same_side` at an interior point of the common initial part of the two edges).
`nomirror_of_L34hyp`: the printed hypothesis of Lemma 34 at `A` ("another tile has a vertex at `A` and its `a` or `c` edge on the ray from `A` along the `b` edge of the first tile")
implies that no mirror tile (`MirrorBeside`) lies beside the first tile.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.SideRun Erdos634.Draft.SideRunGA

namespace Erdos634.Draft.BRPFCInst

variable {N : ℕ}

theorem tile_edge_data (T : Erdos634.Geometry.Tri) {k m j : Fin 3} (hkm : k ≠ m) (hkj : k ≠ j) (hmj : m ≠ j) {A X Y d : Plane}
    (hA : T.pts k = A) (hX : T.pts m = X) (hY : T.pts j = Y) {t s : ℝ} (hXd : X = A + t • d)
    (hs : 0 < s) (hst : s < t) :
    T.basis.coord j (A + s • d) = 0 ∧ ∀ i, i ≠ j → 0 < T.basis.coord i (A + s • d) := by
  have ht : 0 < t := hs.trans hst
  have hx : A + s • d = AffineMap.lineMap A X (s / t) := by
    rw [AffineMap.lineMap_apply, hXd]
    simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul]
    rw [div_mul_cancel₀ _ ht.ne']
    abel
  have hc : ∀ i, T.basis.coord i (A + s • d) =
      (1 - s / t) * (if i = k then 1 else 0) + (s / t) * (if i = m then 1 else 0) := by
    intro i
    rw [hx, AffineMap.apply_lineMap]
    have e1 : T.basis.coord i A = if i = k then 1 else 0 := by
      rw [← hA]; exact AffineBasis.coord_apply T.basis i k
    have e2 : T.basis.coord i X = if i = m then 1 else 0 := by
      rw [← hX]; exact AffineBasis.coord_apply T.basis i m
    rw [e1, e2, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]; ring
  have h1 : 0 < 1 - s / t := by
    have : s / t < 1 := (div_lt_one ht).mpr hst
    linarith
  have h2 : 0 < s / t := div_pos hs ht
  refine ⟨?_, ?_⟩
  · rw [hc]; simp [Ne.symm hkj, Ne.symm hmj]
  · intro i hi
    rw [hc]
    by_cases ik : i = k
    · subst ik; simp [hkm]; linarith
    · by_cases im : i = m
      · subst im; simp [ik]; linarith
      · exfalso
        have : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ i, i ≠ c → i ≠ a → i ≠ b → False := by decide
        exact this k m j hkm hkj hmj i hi ik im

theorem same_side_clash (D : Dissection N) {i1 i2 : Fin N} (hne : i1 ≠ i2) {A d X1 Y1 X2 Y2 : Plane} {t1 t2 : ℝ}
    (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hX1 : X1 = A + t1 • d) (hX2 : X2 = A + t2 • d)
    (h1 : ∃ k m j : Fin 3, k ≠ m ∧ k ≠ j ∧ m ≠ j ∧ (D.tile i1).pts k = A ∧ (D.tile i1).pts m = X1 ∧ (D.tile i1).pts j = Y1)
    (h2 : ∃ k m j : Fin 3, k ≠ m ∧ k ≠ j ∧ m ≠ j ∧ (D.tile i2).pts k = A ∧ (D.tile i2).pts m = X2 ∧ (D.tile i2).pts j = Y2)
    (hsame : 0 < cross d (Y1 - A) * cross d (Y2 - A)) : False := by
  obtain ⟨k1, m1, j1, hkm1, hkj1, hmj1, hA1, hXX1, hYY1⟩ := h1
  obtain ⟨k2, m2, j2, hkm2, hkj2, hmj2, hA2, hXX2, hYY2⟩ := h2
  -- sign
  obtain ⟨σ, hσ, hneg1, hneg2⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * cross d (Y1 - A) < 0 ∧ σ * cross d (Y2 - A) < 0 := by
    rcases lt_or_gt_of_ne (show cross d (Y1 - A) ≠ 0 from fun h => by rw [h] at hsame; simp at hsame) with h | h
    · refine ⟨1, Or.inl rfl, by linarith, ?_⟩
      by_contra hc; push_neg at hc; nlinarith
    · refine ⟨-1, Or.inr rfl, by linarith, ?_⟩
      by_contra hc; push_neg at hc; nlinarith
  set f : Plane →ₗ[ℝ] ℝ := crossL (σ • d) with hf
  have hfv : ∀ v, f v = σ * cross d v := by
    intro v; rw [hf, crossL_apply]
    simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
  have hne0 : f ≠ 0 := by
    intro h0
    have h5 : σ * cross d (Y1 - A) = 0 := by rw [← hfv, h0]; rfl
    linarith
  set c := f A with hc
  have hdd : cross d d = 0 := by simp [cross]; ring
  have hfX : ∀ (t : ℝ), f (A + t • d) = c := by
    intro t
    rw [map_add, map_smul, hfv d, hdd]; simp [hc]
  have hle : ∀ (T : Erdos634.Geometry.Tri) (k m j : Fin 3), k ≠ m → k ≠ j → m ≠ j → ∀ (X Y : Plane) (t : ℝ), T.pts k = A → T.pts m = X → T.pts j = Y → X = A + t • d →
      σ * cross d (Y - A) < 0 → ∀ y ∈ T.carrier, f y ≤ c := by
    intro T k m j hkm hkj hmj X Y t hk hm hj hXd hY y hy
    have hconv : Convex ℝ {y : Plane | f y ≤ c} := convex_halfSpace_le f.isLinear c
    have hsub : Set.range T.pts ⊆ {y : Plane | f y ≤ c} := by
      rintro _ ⟨i, rfl⟩
      simp only [Set.mem_setOf_eq]
      by_cases ik : i = k
      · subst ik; rw [hk]
      · by_cases im : i = m
        · subst im; rw [hm, hXd, hfX]
        · have ij : i = j := by
            by_contra hij
            have : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ i, i ≠ a → i ≠ b → i ≠ c → False := by decide
            exact this k m j hkm hkj hmj i ik im hij
          subst ij; rw [hj]
          have : f Y - c = σ * cross d (Y - A) := by
            rw [hc, ← map_sub, hfv]
          linarith
    exact convexHull_min hsub hconv hy
  set s := min t1 t2 / 2 with hs
  have hsp : 0 < s := by positivity
  have hs1 : s < t1 := by have := min_le_left t1 t2; linarith [lt_min ht1 ht2]
  have hs2 : s < t2 := by have := min_le_right t1 t2; linarith [lt_min ht1 ht2]
  obtain ⟨c1, o1⟩ := tile_edge_data (D.tile i1) hkm1 hkj1 hmj1 hA1 hXX1 hYY1 hX1 hsp hs1
  obtain ⟨c2, o2⟩ := tile_edge_data (D.tile i2) hkm2 hkj2 hmj2 hA2 hXX2 hYY2 hX2 hsp hs2
  exact D.no_second_tile_same_side hne f c hne0
    (hle _ k1 m1 j1 hkm1 hkj1 hmj1 X1 Y1 t1 hA1 hXX1 hYY1 hX1 hneg1) (hle _ k2 m2 j2 hkm2 hkj2 hmj2 X2 Y2 t2 hA2 hXX2 hYY2 hX2 hneg2)
    (x := A + s • d) (hfX s) c1 o1 c2 o2


theorem dist_sq_coord (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem tile_cross_ne (T : Erdos634.Geometry.Tri) {k m j : Fin 3} (hkm : k ≠ m) (hkj : k ≠ j) (hmj : m ≠ j) :
    cross (T.pts m - T.pts k) (T.pts j - T.pts k) ≠ 0 := by
  intro h0
  have hne : T.pts m - T.pts k ≠ 0 := sub_ne_zero.mpr (fun h => hkm (T.indep.injective h).symm)
  obtain ⟨τ, hτ⟩ := parallel_of_cross_eq_zero hne h0
  have hcol : Collinear ℝ (Set.range T.pts) := by
    rw [collinear_iff_of_mem (p₀ := T.pts k) (Set.mem_range_self k)]
    refine ⟨T.pts m - T.pts k, ?_⟩
    rintro _ ⟨i, rfl⟩
    rcases Erdos634.MarchInduction.fin3_cover k m j hkm hkj hmj i with h | h | h
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨τ, by rw [h]; simp [← hτ]⟩
  exact (affineIndependent_iff_not_collinear.mp T.indep) hcol

theorem crossalg (d0 d1 p0 p1 q0 q1 : ℝ) (h1 : q0 ^ 2 + q1 ^ 2 = p0 ^ 2 + p1 ^ 2)
    (hdot : d0 * q0 + d1 * q1 = d0 * p0 + d1 * p1) : (d0 * q1 - d1 * q0) ^ 2 = (d0 * p1 - d1 * p0) ^ 2 := by
  linear_combination (d0 ^ 2 + d1 ^ 2) * h1 - (d0 * q0 + d1 * q1 + d0 * p0 + d1 * p1) * hdot

theorem reflect_cross {A W E R : Plane} (hd : W - A ≠ 0) (hE : cross (W - A) (E - A) ≠ 0)
    (hR : R = EuclideanGeometry.reflection (affineSpan ℝ {A, W}) E) :
    cross (W - A) (R - A) = - cross (W - A) (E - A) := by
  have hA : A ∈ affineSpan ℝ {A, W} := mem_affineSpan ℝ (by simp)
  have hW : W ∈ affineSpan ℝ {A, W} := mem_affineSpan ℝ (by simp)
  have d1 : dist A R = dist A E := by
    rw [hR, EuclideanGeometry.dist_reflection_eq_of_mem _ hA]
  have d2 : dist W R = dist W E := by
    rw [hR, EuclideanGeometry.dist_reflection_eq_of_mem _ hW]
  have hRE : R ≠ E := by
    intro h
    rw [hR, EuclideanGeometry.reflection_eq_self_iff] at h
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
    obtain ⟨r, hr⟩ := h
    apply hE
    have : E - A = r • (W - A) := by
      rw [← hr, AffineMap.lineMap_apply]; simp
    rw [this, cross_smul_right, cross_self]; simp
  have e1 := dist_sq_coord A R
  have e2 := dist_sq_coord A E
  have e3 := dist_sq_coord W R
  have e4 := dist_sq_coord W E
  rw [d1] at e1; rw [d2] at e3
  have q1 : (A 0 - R 0) ^ 2 + (A 1 - R 1) ^ 2 = (A 0 - E 0) ^ 2 + (A 1 - E 1) ^ 2 := by rw [← e1, ← e2]
  have q2 : (W 0 - R 0) ^ 2 + (W 1 - R 1) ^ 2 = (W 0 - E 0) ^ 2 + (W 1 - E 1) ^ 2 := by rw [← e3, ← e4]
  have hd0 : (W 0 - A 0) ^ 2 + (W 1 - A 1) ^ 2 ≠ 0 := by
    intro h0
    apply hd
    have a0 : W 0 - A 0 = 0 := by nlinarith [sq_nonneg (W 0 - A 0), sq_nonneg (W 1 - A 1)]
    have a1 : W 1 - A 1 = 0 := by nlinarith [sq_nonneg (W 0 - A 0), sq_nonneg (W 1 - A 1)]
    ext i; fin_cases i <;> simp <;> linarith
  have hdot : (W 0 - A 0) * (R 0 - A 0) + (W 1 - A 1) * (R 1 - A 1) =
      (W 0 - A 0) * (E 0 - A 0) + (W 1 - A 1) * (E 1 - A 1) := by
    linear_combination (1 / 2 : ℝ) * (q1 - q2)
  have hsq : cross (W - A) (R - A) ^ 2 = cross (W - A) (E - A) ^ 2 := by
    simp only [cross, PiLp.sub_apply]
    exact crossalg (W 0 - A 0) (W 1 - A 1) (E 0 - A 0) (E 1 - A 1) (R 0 - A 0) (R 1 - A 1)
      (by linear_combination q1) hdot
  have hfac : (cross (W - A) (R - A) - cross (W - A) (E - A)) * (cross (W - A) (R - A) + cross (W - A) (E - A)) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exfalso
    apply hRE
    have hc : cross (W - A) (R - A) = cross (W - A) (E - A) := by linarith
    simp only [cross, PiLp.sub_apply] at hc
    have s0 : (R 0 - E 0) * ((W 0 - A 0) ^ 2 + (W 1 - A 1) ^ 2) = 0 := by
      linear_combination (W 0 - A 0) * hdot - (W 1 - A 1) * hc
    have s1 : (R 1 - E 1) * ((W 0 - A 0) ^ 2 + (W 1 - A 1) ^ 2) = 0 := by
      linear_combination (W 1 - A 1) * hdot + (W 0 - A 0) * hc
    have r0 := (mul_eq_zero.mp s0).resolve_right hd0
    have r1 := (mul_eq_zero.mp s1).resolve_right hd0
    ext i; fin_cases i <;> simp <;> linarith
  · linarith

/-- **Printed hypothesis of Lemma 34 at the end `A'`** for the first tile `i₀` (c edge on the side, alpha at `A'`, `b` edge to `W`): another tile has a vertex at `A'` and its
`a` or `c` edge on the ray from `A'` along the `b` edge. -/
def L34Hyp (D₀ : CongruentDissection N) (e f : ℝ) (A' : Plane) (i₀ : Fin N) : Prop :=
  ∀ E W : Plane, HasV D₀ i₀ A' E W → dist W A' = f ^ 2 - e ^ 2 →
    ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D₀ T' A' X Y ∧ X = A' + t • (W - A') ∧
      (dist X A' = e * f ∨ dist X A' = f ^ 2)

theorem nomirror_of_L34hyp (D₀ : CongruentDissection N) {e f : ℝ} (he : 0 < e) (hef : e < f)
    (hba : f ^ 2 - e ^ 2 ≠ e * f) (A' : Plane) (i₀ T : Fin N) (hyp : L34Hyp D₀ e f A' i₀) :
    ¬ MirrorBeside D₀ e f A' i₀ T := by
  rintro ⟨E, W, R, hV0, hWd, hVT, hR⟩
  obtain ⟨T', hT'ne, X, Y, t, ht, hVT', hXd, hlen⟩ := hyp E W hV0 hWd
  have hf0 : 0 < f := he.trans hef
  have hb0 : 0 < f ^ 2 - e ^ 2 := by nlinarith
  have hdne : W - A' ≠ 0 := by
    intro h0
    have : W = A' := sub_eq_zero.mp h0
    rw [this, dist_self] at hWd; linarith
  obtain ⟨k0, m0, j0, hkm0, hkj0, hmj0, hk0, hm0, hj0⟩ := hV0
  have hcE : cross (W - A') (E - A') ≠ 0 := by
    have := tile_cross_ne (D₀.tile i₀) hkj0 hkm0 hmj0.symm
    rwa [hj0, hk0, hm0] at this
  have hcR : cross (W - A') (R - A') = - cross (W - A') (E - A') := reflect_cross hdne hcE hR
  have hVT0 := hVT
  obtain ⟨kT, mT, jT, hkmT, hkjT, hmjT, hkT, hmT, hjT⟩ := hVT
  have hVT'0 := hVT'
  obtain ⟨kT', mT', jT', hkm', hkj', hmj', hk', hm', hj'⟩ := hVT'
  have hcY : cross (W - A') (Y - A') ≠ 0 := by
    have := tile_cross_ne (D₀.tile T') hkm' hkj' hmj'
    rw [hk', hm', hj', hXd] at this
    intro h0
    apply this
    have e1 : A' + t • (W - A') - A' = t • (W - A') := by abel
    rw [e1, cross_smul_left, h0]; ring
  have hW1 : W = A' + (1 : ℝ) • (W - A') := by simp
  have hh2 : ∃ k m j : Fin 3, k ≠ m ∧ k ≠ j ∧ m ≠ j ∧ (D₀.tile T').pts k = A' ∧ (D₀.tile T').pts m = X ∧ (D₀.tile T').pts j = Y :=
    ⟨kT', mT', jT', hkm', hkj', hmj', hk', hm', hj'⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hcE hcY) with hneg | hpos
  · -- same side as the mirror tile T
    have hTT' : T ≠ T' := by
      rintro rfl
      rcases hVT0.cases mT' with h | h | h
      · rw [hm'] at h
        rw [h] at hXd
        have : t • (W - A') = 0 := by
          have := hXd; rw [eq_comm] at this; simpa using this
        rcases smul_eq_zero.mp this with h0 | h0
        · linarith
        · exact hdne h0
      · rw [hm'] at h
        rw [h] at hlen
        rcases hlen with h1 | h1 <;> rw [hWd] at h1
        · exact hba h1
        · nlinarith
      · rw [hm'] at h
        rw [h] at hXd
        have e1 : R - A' = t • (W - A') := by rw [hXd]; abel
        have : cross (W - A') (R - A') = 0 := by rw [e1, cross_smul_right, cross_self]; ring
        rw [this] at hcR
        exact hcE (by linarith)
    refine same_side_clash D₀.toDissection hTT' (A := A') (d := W - A') (X1 := W) (Y1 := R) (X2 := X) (Y2 := Y)
      (t1 := 1) (t2 := t) one_pos ht hW1 hXd ⟨kT, mT, jT, hkmT, hkjT, hmjT, hkT, hmT, hjT⟩ hh2 ?_
    rw [hcR]; nlinarith [hneg]
  · refine same_side_clash D₀.toDissection (Ne.symm hT'ne) (A := A') (d := W - A') (X1 := W) (Y1 := E) (X2 := X) (Y2 := Y)
      (t1 := 1) (t2 := t) one_pos ht hW1 hXd ⟨k0, j0, m0, hkj0, hkm0, hmj0.symm, hk0, hj0, hm0⟩ hh2 ?_
    nlinarith [hpos]

/-- **Printed Lemma 34, instance S1 (the base `AC` of the isosceles-beta triangle, corners beta, beta; the printed hypothesis is vacuous there because the tile at each end has beta).**
The edge decomposition of `AC` has at least `k` `c` edges.  (= `BeesonRosu37b1.base_counts`.) -/
theorem lemma34_base (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (D₀ : CongruentDissection N)
    (hT : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.target ((k : ℝ) ^ 3) ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)))
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2)) :
    ∃ x y z : ℕ, (x : ℤ) * ((k : ℤ) * m) + y * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + z * (k : ℤ) ^ 2 =
        (m : ℤ) * (((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + 2 * (k : ℤ) ^ 2) ∧ k ≤ z :=
  Erdos634.BeesonRosu37b1.base_counts k m hm hmk hco D₀ hT hMod

/-- **Printed Lemma 34, instance S2 (the leg `AB`, corner beta at `A`, corner `3 alpha` at `B`), with the PRINTED hypothesis at `B`** (`L34Hyp` for every first tile `i₀` laying a `c` edge
on the leg with its alpha angle at `B`) in place of the project's `hNoM`: the leg has at least `k` `c` edges. -/
theorem lemma34_leg (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (D₀ : CongruentDissection N)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (τ : Equiv.Perm (Fin 3))
    (hApex : cornerAngle (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) =
      3 * Erdos634.BaseBetaTargetCoord.modelAlpha (m : ℝ) (k : ℝ))
    (hBeta : cornerAngle (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) (D₀.target.pts (τ 2)) =
      Erdos634.BaseBetaTargetCoord.modelBeta (m : ℝ) (k : ℝ))
    (hlen : dist (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) = (k : ℝ) ^ 3)
    (hL34 : ∀ i₀ : Fin N, Erdos634.Draft.SideRunG.LaysBaseOn D₀ (m : ℝ) (k : ℝ) (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) i₀
        Erdos634.Draft.W2E1.Ty.C1 0 → L34Hyp D₀ (m : ℝ) (k : ℝ) (D₀.target.pts (τ 0)) i₀) :
    ∃ x y z : ℕ, (x : ℤ) * ((k : ℤ) * m) + y * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + z * (k : ℤ) ^ 2 = (k : ℤ) ^ 3 ∧ k ≤ z := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmkR : (m : ℝ) < k := by exact_mod_cast hmk
  have hba : (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ≠ (m : ℝ) * k := by
    intro h
    have hz : (k : ℤ) ^ 2 - (m : ℤ) ^ 2 = ((1 : ℕ) : ℤ) * ((k : ℤ) * m) := by
      have : ((k : ℤ) ^ 2 - (m : ℤ) ^ 2 : ℤ) = ((k : ℤ) * m : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) ^ 2 - (m : ℝ) ^ 2 = (k : ℝ) * m)
      simpa using this
    exact Erdos634.Draft.BeesonFan9.not_b_mul_a (k := k) (m := m) (by exact_mod_cast hm) (by exact_mod_cast hmk)
      (Nat.isCoprime_iff_coprime.mpr hco) 1 hz
  exact Erdos634.BeesonRosu37c2.leg_counts_nomirror k m hm hmk hco D₀ hMod τ hApex hBeta hlen
    (fun i₀ T hLay => nomirror_of_L34hyp D₀ hmR hmkR hba _ i₀ T (hL34 i₀ hLay))

end Erdos634.Draft.BRPFCInst

#print axioms Erdos634.Draft.BRPFCInst.nomirror_of_L34hyp
#print axioms Erdos634.Draft.BRPFCInst.lemma34_leg
#print axioms Erdos634.Draft.BRPFCInst.lemma34_base
