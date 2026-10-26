import Mathlib
import Erdos634.Draft.BRPFW4S7N
import Erdos634.Draft.BRPFW4S7Pos
import Erdos634.Draft.BRPFW4S7O
import Erdos634.Draft.BRPFW4S7R
import Erdos634.Draft.BRPFW4S7I

/-!
# BRPF W4, S7 (module Q): `s <= n` is redundant in printed Lemma 32 for `r >= 1`

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemma 32), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
* `vertex_not_midpoint`: a vertex of a triangle is not the midpoint of two distinct points of the triangle (barycentric coordinates).
* `trap_beyond_run_false`: for `r >= 1` and `s > n` the trapezoid `T(s, r)` cannot occur: it contains the tile `Delta_{n,0}` (vertices `V`, `V + c e`, `V + b j0`, `V` the stop vertex).  If `StoppedAt` is by a target vertex, `V` would be the midpoint of
  `V - c e` (run tile) and `V + c e` (`Delta_{n,0}`), both in the target; if by a `gamma` tile with an edge from `V` along `e`, that tile is north (side of `T`) and overlaps `Delta_{n,0}` (`two_north_tiles`) unless equal, but `Delta_{n,0}` shows `alpha`
  at `V` (law of cosines, same corner as `Tile1`), and `alpha <> gamma`.
* `printedL32_noSN`: `PrintedL32` for `r >= 1` without `s <= n`, `HasSides`, `alpha` irrational and `r < s`.
For `r = 0` the hypothesis `s <= n` is NOT redundant by this argument: `EastB` at `i0 >= n` (row 0, beyond the run end) can be the stop tile itself (`gamma` at `V`, `b` edge along `S`, north); see `BRPFW4S7Blockers`.
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7Q
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun
set_option maxHeartbeats 1600000

/-- a vertex of a triangle is not the midpoint of two distinct points of the triangle -/
theorem vertex_not_midpoint (T : Erdos634.Geometry.Tri) (i : Fin 3) (p q : Plane) (hp : p ∈ T.carrier) (hq : q ∈ T.carrier)
    (h : T.pts i = midpoint ℝ p q) : p = T.pts i := by
  rw [Erdos634.Geometry.Tri.carrier_eq_nonneg_coord] at hp hq
  have hp' : ∀ j, 0 ≤ T.basis.coord j p := hp
  have hq' : ∀ j, 0 ≤ T.basis.coord j q := hq
  have hbi : (T.basis : Fin 3 → Plane) i = T.pts i := rfl
  have hz : ∀ j, j ≠ i → T.basis.coord j p = 0 := by
    intro j hj
    have h1 : T.basis.coord j (T.pts i) = 0 := by rw [← hbi]; exact T.basis.coord_apply_ne hj
    rw [h, AffineMap.map_midpoint, midpoint_eq_smul_add] at h1
    have := hp' j; have := hq' j
    simp only [smul_eq_mul, invOf_eq_inv] at h1
    have h2 : T.basis.coord j p + T.basis.coord j q = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · norm_num at h3
      · exact h3
    linarith
  have hsum := T.basis.sum_coord_apply_eq_one p
  have hone : T.basis.coord i p = 1 := by
    rw [← hsum]
    symm
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro j _ hj; exact hz j hj
  have hlin := T.basis.linear_combination_coord_eq_self p
  have hs : ∑ j, T.basis.coord j p • (T.basis : Fin 3 → Plane) j = T.basis.coord i p • (T.basis : Fin 3 → Plane) i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by rw [hz j hj, zero_smul])
  rw [← hlin, hs, hone, one_smul]; exact hbi

theorem localAngle_of_hasV {N : ℕ} (D : CongruentDissection N) {t : Fin N} {P A B : Plane} (h : HasV D t P A B) :
    (D.tile t).localAngle P = cornerAngle A P B := by
  obtain ⟨k0, m0, j0', hkm, hkj, hmj, hk0, hm0, hj0⟩ := h
  rw [← hk0, Erdos634.Geometry.Tri.localAngle_vertex]
  show cornerAngle ((D.tile t).pts (k0 + 1)) ((D.tile t).pts k0) ((D.tile t).pts (k0 + 2)) = _
  rcases Erdos634.Draft.BRPFW4S7O.fin3_cases k0 m0 j0' hkm hkj hmj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, hm0, hj0, hk0]
  · rw [← h1, ← h2, hm0, hj0, hk0]
    unfold cornerAngle; exact EuclideanGeometry.angle_comm _ _ _

theorem alpha_pos_general (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) : 0 < alphaT m k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk : (0 : ℝ) < k := lt_trans hm' hmk'
  have h : alphaT m k = 2 * Real.arcsin ((m : ℝ) / (2 * (k : ℝ))) :=
    Erdos634.Draft.BRPFW4S7R.modelAlpha_eq (m : ℝ) (k : ℝ) hm' hmk'
  rw [h]; have : 0 < Real.arcsin ((m : ℝ) / (2 * (k : ℝ))) := Real.arcsin_pos.mpr (by positivity)
  linarith

theorem alpha_ne_gamma (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) : alphaT m k ≠ gammaT m k := by
  intro h
  have hrel := Erdos634.BaseBetaTargetCoord.modelAngle_rel (m : ℝ) (k : ℝ)
  have hb : 0 ≤ Erdos634.BaseBetaTargetCoord.modelBeta (m : ℝ) (k : ℝ) := Real.arccos_nonneg _
  have ha := alpha_pos_general m k hm hmk
  have ha' : alphaT m k = Erdos634.BaseBetaTargetCoord.modelAlpha (m : ℝ) (k : ℝ) := rfl
  have hg : gammaT m k = Real.pi - alphaT m k - betaT m k := rfl
  have hb' : betaT m k = Erdos634.BaseBetaTargetCoord.modelBeta (m : ℝ) (k : ℝ) := rfl
  rw [hg, hb'] at h
  rw [ha'] at h ha
  linarith

theorem cross_ne_zero_of_hasV' {N : ℕ} (D : CongruentDissection N) {t : Fin N} {A B C : Plane} (h : HasV D t A B C) :
    cross (B - A) (C - A) ≠ 0 := Erdos634.Draft.BRPFW4S7P.cross_ne_zero_of_hasV D h

theorem cross_smul_left_Q (r : ℝ) (u v : Plane) : cross (r • u) v = r * cross u v := by
  unfold cross; simp; ring

theorem tile_vertex_mem {N : ℕ} (D : CongruentDissection N) {t : Fin N} {P A B : Plane} (h : HasV D t P A B) :
    P ∈ D.target.carrier ∧ A ∈ D.target.carrier ∧ B ∈ D.target.carrier := by
  obtain ⟨k, m, j, -, -, -, hk, hm, hj⟩ := h
  have hs := Erdos634.Geometry.tile_subset_target D.toDissection t
  exact ⟨hs (subset_convexHull ℝ _ ⟨k, hk⟩), hs (subset_convexHull ℝ _ ⟨m, hm⟩), hs (subset_convexHull ℝ _ ⟨j, hj⟩)⟩

/-- **A trapezoid `T(s, r)` with `r >= 1` and `s > n` cannot occur**: it contains the tile `Delta_{n,0}` at the stop vertex `V`, which contradicts the stop (a target vertex is not interior to a segment of the target; a `gamma` tile with an edge from `V` along the line would overlap `Delta_{n,0}`, whose angle at `V` is `alpha`). -/
theorem trap_beyond_run_false {N : ℕ} (D : CongruentDissection N) (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (U e j0 : Plane)
    (n s r : ℕ) (he : ‖e‖ = 1) (hside : ∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) (hn1 : 1 ≤ n)
    (hrun : CRun D ((k : ℝ) ^ 2) U e n)
    (hstop : StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e)
    (ht1 : Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0) (hr1 : 1 ≤ r) (hns : n < s)
    (hT : Trap D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) s r) : False := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk : (0 : ℝ) < k := lt_trans hm' hmk'
  have hc0 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hb0 : (0 : ℝ) < (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
  set c : ℝ := (k : ℝ) ^ 2 with hcdef
  set b : ℝ := (k : ℝ) ^ 2 - (m : ℝ) ^ 2 with hbdef
  set V : Plane := U + ((n : ℝ) * c) • e with hVdef
  have hcrj := ht1.1
  have hang1 : cornerAngle (U + c • e) U (U + b • j0) = alphaT m k := by
    obtain ⟨t, k0, m0, j0', h1, h2, h3, hk0, hm0, hj0, hang⟩ := Erdos634.Draft.BRPFW4S7N.tile1_corner D _ _ _ U e j0 ht1
    exact hang
  -- the tile Delta_{n,0}
  obtain ⟨t', hV'⟩ := hT.1 n 0 (by omega) (by omega)
  have e1 : xl U e j0 c b (n : ℝ) ((0 : ℕ) : ℝ) = V := by unfold xl; simp [hVdef]
  have e2 : xl U e j0 c b ((n : ℝ) + 1) ((0 : ℕ) : ℝ) = V + c • e := by
    unfold xl; simp [hVdef, add_mul, add_smul]; abel
  have e3 : xl U e j0 c b (n : ℝ) (((0 : ℕ) : ℝ) + 1) = V + b • j0 := by unfold xl; simp [hVdef]
  have hV'' : HasV D t' V (V + c • e) (V + b • j0) := by
    have := hV'
    simp only [Nat.cast_zero] at this
    rw [show xl U e j0 c b (n : ℝ) 0 = V by rw [← e1]; simp,
      show xl U e j0 c b ((n : ℝ) + 1) 0 = V + c • e by rw [← e2]; simp,
      show xl U e j0 c b (n : ℝ) (0 + 1) = V + b • j0 by rw [← e3]; simp] at this
    exact this
  have hune : e ≠ 0 := by intro h0; rw [h0] at he; simp at he
  obtain ⟨hVc, hQc, hWc⟩ := tile_vertex_mem D hV''
  rcases hstop with ⟨i, hi⟩ | ⟨t'', δ, W'', hδ, hV2, hang2⟩
  · -- the stop vertex is a vertex of the target
    obtain ⟨tr, htr⟩ := hrun
    obtain ⟨W0, hW0, -⟩ := htr (n - 1) (by omega)
    obtain ⟨hPc, -, -⟩ := tile_vertex_mem D hW0
    have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1]; simp
    have hp : U + (((n - 1 : ℕ) : ℝ) * c) • e = V - c • e := by
      rw [hcast, hVdef]; module
    rw [hp] at hPc
    have hmid : D.target.pts i = midpoint ℝ (V - c • e) (V + c • e) := by
      rw [← hi, midpoint_eq_smul_add, invOf_eq_inv]; module
    have := vertex_not_midpoint D.target i (V - c • e) (V + c • e) hPc hQc hmid
    rw [hi] at this
    have h0 : c • e = 0 := sub_eq_self.mp this
    rcases smul_eq_zero.mp h0 with h | h
    · exact hc0.ne' h
    · exact hune h
  · -- stopped by a gamma tile: it overlaps Delta_{n,0}
    obtain ⟨-, hA2, hW2⟩ := tile_vertex_mem D hV2
    have hside2 := hside W'' hW2
    have hcrV : cross e (W'' - V) = cross e (W'' - U) := by
      rw [hVdef]; simp [cross]; ring
    have hne2 : cross e (W'' - V) ≠ 0 := by
      have h := cross_ne_zero_of_hasV' D hV2
      have : V + δ • e - V = δ • e := by abel
      rw [this, cross_smul_left_Q] at h
      intro h0; apply h; rw [h0]; ring
    have hW2n : 0 < cross e (W'' - V) := by rw [hcrV]; exact lt_of_le_of_ne hside2 (by rw [← hcrV]; exact hne2.symm)
    have hjn : 0 < cross e (V + b • j0 - V) := by
      have : V + b • j0 - V = b • j0 := by abel
      rw [this, Erdos634.Geometry.cross_smul_right]
      exact mul_pos hb0 hcrj
    have htt : t'' = t' := by
      by_contra hne
      exact Erdos634.Draft.BRPFW4S7O.two_north_tiles D hne (l1 := δ) (l2 := c) hδ hc0 hV2 hV'' (by abel) (by abel) hW2n hjn
    subst htt
    rw [localAngle_of_hasV D hV''] at hang2
    have htr : cornerAngle (V + c • e) V (V + b • j0) = cornerAngle (U + c • e) U (U + b • j0) := by
      unfold cornerAngle EuclideanGeometry.angle
      simp [vsub_eq_sub, hVdef]
    rw [htr, hang1] at hang2
    exact alpha_ne_gamma m k hm hmk hang2

def PrintedL32_noSN : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n s r : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 → ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    1 ≤ r →
    ¬ (Trap D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) s r ∧
       ∃ i0 : ℕ, i0 < s - r ∧ EastB D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) r i0)

/-- **Printed Lemma 32 for `r >= 1` without the hypothesis `s <= n`** (and without `HasSides`, `alpha` irrational, `r < s`): a trapezoid `T(s, r)` with `s > n` would contain `Delta_{n,0}` at the stop vertex. -/
theorem printedL32_noSN : PrintedL32_noSN := by
  intro N D k m U e j0 n s r hm1 hmk hco hnoG he hj hside hn1 hrun hnk hstop ht1 hr1
  by_cases hsn : s ≤ n
  · exact Erdos634.Draft.BRPFW4S7I.printedL32_noIrrSidesRS1 N D k m U e j0 n s r hm1 hmk hco hnoG he hj hside hn1 hrun hnk hstop ht1 hsn
  · rintro ⟨hT, -⟩
    exact trap_beyond_run_false D k m hm1 hmk U e j0 n s r he hside hn1 hrun hstop ht1 hr1 (by omega) hT

end Erdos634.Draft.BRPFW4S7Q

#print axioms Erdos634.Draft.BRPFW4S7Q.trap_beyond_run_false
#print axioms Erdos634.Draft.BRPFW4S7Q.printedL32_noSN
