import Mathlib
import Erdos634.Draft.BRPFW4Bridge7
import Erdos634.MarchOverlap
import Erdos634.Draft.BRPFW4S7R

/-!
# BRPF W4, S7 (module O): two tiles cannot both lie north of a line with an edge along the same ray from a common vertex; `1 <= r` is redundant in printed Lemma 32

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemma 32), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
`two_north_tiles`: two distinct tiles of a dissection with a common vertex `P`, edges `P -> P + l1 e`, `P -> P + l2 e` along the same ray and third vertices strictly north of `e`, overlap (`MarchOverlap.wedge_disjoint_combo`).
`eastB_row0_false`: no `EastB` tile at row `r = 0` inside a run.  `printedL32_noIrrRS1`: `PrintedL32` without the hypotheses `alpha` irrational (`BRPFW4S7R.alphaT_irrational`), `r < s` and `1 <= r`.
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7O
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun
set_option maxHeartbeats 800000

theorem fin3_cases (k m j : Fin 3) (h1 : k ≠ m) (h2 : k ≠ j) (h3 : m ≠ j) :
    (m = k + 1 ∧ j = k + 2) ∨ (m = k + 2 ∧ j = k + 1) := by revert k m j; decide

theorem fin3_cases2 : ∀ k m j m' j' : Fin 3, k ≠ m → k ≠ j → m ≠ j → k ≠ m' → k ≠ j' → m' ≠ j' →
    (m = m' ∧ j = j') ∨ (m = j' ∧ j = m') := by decide

theorem combo_of_hasV {N : ℕ} (D : CongruentDissection N) {t : Fin N} {P A W : Plane} (h : HasV D t P A W) (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    ∃ (k : Fin 3) (α β : ℝ), 0 < α ∧ 0 < β ∧ (D.tile t).pts k = P ∧
      x • (A - P) + y • (W - P) = α • ((D.tile t).pts (k + 1) - (D.tile t).pts k) + β • ((D.tile t).pts (k + 2) - (D.tile t).pts k) := by
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h
  rcases fin3_cases k m j hkm hkj hmj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨k, x, y, hx, hy, hk, by rw [hk, hm, hj]⟩
  · exact ⟨k, y, x, hy, hx, hk, by rw [hk, hm, hj]; abel⟩

theorem plane_cramer (e w1 w2 : Plane) :
    cross e w1 • w2 = cross e w2 • w1 - cross w1 w2 • e := by
  ext i; fin_cases i <;> simp [cross] <;> ring

/-- **Two distinct tiles of a dissection cannot both lie north of a line with an edge along the same ray from a common vertex**: their wedges at the vertex overlap. -/
theorem two_north_tiles {N : ℕ} (D : CongruentDissection N) {t1 t2 : Fin N} (hne : t1 ≠ t2) {P e A1 W1 A2 W2 : Plane} {l1 l2 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (h1 : HasV D t1 P A1 W1) (h2 : HasV D t2 P A2 W2)
    (hA1 : A1 - P = l1 • e) (hA2 : A2 - P = l2 • e) (hW1 : 0 < cross e (W1 - P)) (hW2 : 0 < cross e (W2 - P)) : False := by
  set w1 := W1 - P with hw1
  set w2 := W2 - P with hw2
  set a1 := cross e w1 with ha1
  set a2 := cross e w2 with ha2
  set X := cross w1 w2 with hX
  set p : ℝ := -X / a1 with hp
  set q : ℝ := a2 / a1 with hq
  have hq0 : 0 < q := by rw [hq]; exact div_pos hW2 hW1
  have hw2e : w2 = p • e + q • w1 := by
    have h := plane_cramer e w1 w2
    have : a1 • w2 = (-X) • e + a2 • w1 := by rw [← ha1] at h; rw [h]; rw [neg_smul]; abel
    have ha1' : a1 ≠ 0 := hW1.ne'
    calc w2 = (1 / a1) • (a1 • w2) := by rw [smul_smul, one_div, inv_mul_cancel₀ ha1', one_smul]
      _ = (1 / a1) • ((-X) • e + a2 • w1) := by rw [this]
      _ = p • e + q • w1 := by rw [smul_add, smul_smul, smul_smul, hp, hq]; congr 2 <;> ring
  set M : ℝ := |p| + |p| / q + 1 with hM
  have hM1 : 0 < p + M := by
    have := neg_abs_le p; have : 0 ≤ |p| / q := div_nonneg (abs_nonneg _) hq0.le; have := abs_nonneg p; linarith
  have hM2 : 0 < M - p / q := by
    have h1' : p / q ≤ |p| / q := div_le_div_of_nonneg_right (le_abs_self p) hq0.le
    have := abs_nonneg p; have : 0 ≤ |p| / q := div_nonneg (abs_nonneg _) hq0.le; linarith
  set v : Plane := w1 + w2 + M • e with hv
  obtain ⟨k1, α1, β1, hα1, hβ1, hk1, hc1⟩ := combo_of_hasV D h1 ((p + M) / l1) (1 + q) (div_pos hM1 hl1) (by linarith)
  obtain ⟨k2, α2, β2, hα2, hβ2, hk2, hc2⟩ := combo_of_hasV D h2 ((M - p / q) / l2) (1 + 1 / q) (div_pos hM2 hl2) (by positivity)
  have hv1 : v = α1 • ((D.tile t1).pts (k1 + 1) - (D.tile t1).pts k1) + β1 • ((D.tile t1).pts (k1 + 2) - (D.tile t1).pts k1) := by
    rw [← hc1, hA1]
    have : ((p + M) / l1) • (l1 • e) = (p + M) • e := by rw [smul_smul]; congr 1; field_simp
    rw [this, hv, hw2e]
    module
  have hv2 : v = α2 • ((D.tile t2).pts (k2 + 1) - (D.tile t2).pts k2) + β2 • ((D.tile t2).pts (k2 + 2) - (D.tile t2).pts k2) := by
    rw [← hc2, hA2]
    have : ((M - p / q) / l2) • (l2 • e) = (M - p / q) • e := by rw [smul_smul]; congr 1; field_simp
    rw [this, hv]
    have hw1e : w1 = (1 / q) • w2 - (p / q) • e := by
      have : q • w1 = w2 - p • e := by rw [hw2e]; abel
      calc w1 = (1 / q) • (q • w1) := by rw [smul_smul, one_div, inv_mul_cancel₀ hq0.ne', one_smul]
        _ = (1 / q) • (w2 - p • e) := by rw [this]
        _ = (1 / q) • w2 - (p / q) • e := by rw [smul_sub, smul_smul]; congr 2; ring
    rw [hw1e]
    module
  exact Erdos634.MarchOverlap.Dissection.wedge_disjoint_combo D.toDissection hne (by rw [hk1, hk2]) hα1 hβ1 hα2 hβ2 hv1 hv2

theorem tile_pts_inj {N : ℕ} (D : CongruentDissection N) (t : Fin N) {k k' : Fin 3} (h : (D.tile t).pts k = (D.tile t).pts k') : k = k' :=
  (D.tile t).indep.injective h

/-- **No `EastB` tile on the base row `l_0` of a run**: a tile north of `l_0` with a `b` edge running east from the lattice point `x(i0, 0)` of a run tile would overlap the run tile (`c` edge from the same point), or be the run tile (degenerate). -/
theorem eastB_row0_false {N : ℕ} (D : CongruentDissection N) (U e j0 : Plane) (c b : ℝ) (hc : 0 < c) (hb : 0 < b) (hbc : b ≠ c)
    (n i0 : ℕ) (hrun : CRun D c U e n) (hi0 : i0 < n) : ¬ EastB D U e j0 c b 0 i0 := by
  rintro ⟨tE, Y, hE, hY⟩
  obtain ⟨tr, htr⟩ := hrun
  obtain ⟨W, hW, hWn⟩ := htr i0 hi0
  have hP : xl U e j0 c b (i0 : ℝ) ((0 : ℕ) : ℝ) = U + ((i0 : ℝ) * c) • e := by
    unfold xl; simp
  rw [hP] at hE hY
  have hcr : cross e (U + ((i0 : ℝ) * c) • e - U) = 0 := by
    simp [cross]; ring
  have hWn' : 0 < cross e (W - (U + ((i0 : ℝ) * c) • e)) := by
    have : W - (U + ((i0 : ℝ) * c) • e) = (W - U) - ((i0 : ℝ) * c) • e := by abel
    rw [this]; simp [cross] at hWn ⊢; nlinarith
  have hYn : 0 < cross e (Y - (U + ((i0 : ℝ) * c) • e)) := hY
  have hA1 : U + (((i0 : ℝ) + 1) * c) • e - (U + ((i0 : ℝ) * c) • e) = c • e := by
    rw [add_mul, one_mul, add_smul]; abel
  have hA2 : U + ((i0 : ℝ) * c) • e + b • e - (U + ((i0 : ℝ) * c) • e) = b • e := by abel
  by_cases hts : tr i0 = tE
  · -- same tile: three collinear vertices
    subst hts
    obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := hW
    obtain ⟨k', m', j', hkm', hkj', hmj', hk', hm', hj'⟩ := hE
    have hkk : k = k' := tile_pts_inj D _ (hk.trans hk'.symm)
    subst hkk
    -- {m, j} = {m', j'}
    have hcase : (m = m' ∧ j = j') ∨ (m = j' ∧ j = m') := fin3_cases2 k m j m' j' hkm hkj hmj hkm' hkj' hmj'
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- A1 = P + b e = P + c e
      have : U + (((i0 : ℝ) + 1) * c) • e = U + ((i0 : ℝ) * c) • e + b • e := hm.symm.trans hm'
      have h2 : c • e = b • e := by
        have := congrArg (fun z => z - (U + ((i0 : ℝ) * c) • e)) this
        simp only at this; rw [hA1, hA2] at this; exact this
      have hc' : (c - b) • e = 0 := by rw [sub_smul, h2]; simp
      have he0 : e = 0 := by
        rcases smul_eq_zero.mp hc' with h | h
        · exact absurd (sub_eq_zero.mp h) (Ne.symm hbc)
        · exact h
      subst he0
      simp [cross] at hWn'
    · -- A1 = Y
      have : U + (((i0 : ℝ) + 1) * c) • e = Y := hm.symm.trans hj'
      rw [← this, hA1] at hYn
      simp [cross, smul_eq_mul] at hYn
      nlinarith [mul_comm c (e 0 * e 1)]
  · exact two_north_tiles D hts (l1 := c) (l2 := b) hc hb hW hE hA1 hA2 hWn' hYn

def PrintedL32_noIrrRS1 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n s r : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 → ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    s ≤ n →
    ¬ (Trap D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) s r ∧
       ∃ i0 : ℕ, i0 < s - r ∧ EastB D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) r i0)

/-- **Printed Lemma 32 without `alpha` irrationality, without `r < s` and without `1 <= r`.**  For `r = 0` the conclusion follows from the run alone (`eastB_row0_false`: an `EastB` tile at `x(i0,0)` overlaps the run tile). -/
theorem printedL32_noIrrRS1 : PrintedL32_noIrrRS1 := by
  intro N D k m U e j0 n s r hm1 hmk hco hS hnoG he hj hside hn1 hrun hnk hstop ht1 hsn
  by_cases hr : 1 ≤ r
  · exact Erdos634.Draft.BRPFW4S7R.printedL32_noIrrRS N D k m U e j0 n s r hm1 hmk hco hS hnoG he hj hside hn1 hrun hnk hstop ht1 hr hsn
  · have hr0 : r = 0 := by omega
    subst hr0
    rintro ⟨-, i0, hi0, hE⟩
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
    refine eastB_row0_false D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) (by positivity) (by nlinarith) (by nlinarith) n i0 hrun (by omega) hE

end Erdos634.Draft.BRPFW4S7O

#print axioms Erdos634.Draft.BRPFW4S7O.two_north_tiles
#print axioms Erdos634.Draft.BRPFW4S7O.eastB_row0_false
#print axioms Erdos634.Draft.BRPFW4S7O.printedL32_noIrrRS1
