import Erdos634.Draft.Wk52I

/-!
# Wk52J: the reduced polygon is counterclockwise (DCG 19 Lemma 7, atom R5s, orientation part J)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7;
Beeson-Zhang style winding layer (`WN.simple_wind_dichotomy_plane`, `Wk25ShoeW01.shoe_pos_of_W01'`).
* `windP_newVF_one`: with the `12 l` smallness, there is a point `z` off all edges of `A'` with `windP A' z = 1`: take a point just to the left of the unchanged edge `V_2 V_3`
  (`left_one`, `windP A z = 1`), farther than `6 l` from the side; then it misses all edges of `A`, `A'` and of the trapezoids and lies outside every `T_j`, so `wind_strip` gives `windP A' z = windP A z - 0 = 1`.
* `shoe_newVF_pos`: a simple `A'` (as `SimpleLoop`) with a point of winding number `1` has winding values in `{0, 1}` (dichotomy with sign `sigma`, `sigma = 1`) hence `0 < shoe`.
-/

namespace Erdos634.Draft.Wk52

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51 Erdos634.Draft.Wk25W01Aux Erdos634.Draft.Wk25ShoeW01
open Erdos634.CertCoord Erdos634.Draft.Wk23ConvexAngleBridge2 Erdos634.Draft.Wk25LeftCollar
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk25Shoe (shoe)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m M : ℕ}

theorem windP_newVF_one (H : RedOK B y t m) (hN : B.N = M + 3) (hM : 0 < M)
    (hS : ∀ z : Plane, (∃ p ∈ segment ℝ (B.P.v 0) (B.P.v 1), dist z p ≤ 12 * ell B m) → z ∉ Kset B M) :
    ∃ z : Plane, z ∉ edgeSetP (newVF B m) ∧ windP (newVF B m) z = 1 := by
  have hl : 0 < ell B m := ell_pos H
  have hinj := inj_gen B.P B.adm.ccw
  have hW := W01_of_shoe_pos B.P.three_le B.P hinj B.adm.ccw
  set j : Fin B.N := ((0 + 2 : ℕ) : Fin B.N) with hj
  obtain ⟨u', hu', hsu⟩ := left_one B.P.three_le B.P hinj hW j (t := 1 / 2) (by norm_num) (by norm_num)
  set e' : Plane := B.P.v (j + 1) - B.P.v j with he'
  set R : ℝ := ‖rot e'‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  set s : ℝ := min (u' / 2) (ell B m / (R + 1)) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  have hs1 : s < u' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsR : s * (R + 1) ≤ ell B m := by
    calc s * (R + 1) ≤ (ell B m / (R + 1)) * (R + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ell B m := div_mul_cancel₀ _ (by positivity)
  obtain ⟨hzA, hw⟩ := hsu s hs0 hs1
  set p0 : Plane := B.P.v j + (1 / 2 : ℝ) • e' with hp0
  set z : Plane := B.P.v j + (1 / 2 : ℝ) • e' + s • rot e' with hz
  have hp0K : p0 ∈ Kset B M := by
    have e : KE B 0 = segment ℝ (B.P.v j) (B.P.v (j + 1)) := vN_edge B hN hM
    apply KE_sub hM
    rw [e, segment_eq_image']
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp only [he', hp0]⟩
  have hdz : dist z p0 = s * R := by
    rw [dist_eq_norm, hz, hp0, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
  have hfar : z ∉ Nbd B (6 * ell B m) := by
    rintro ⟨q, hq, hd⟩
    apply hS p0 ⟨q, hq, ?_⟩ hp0K
    calc dist p0 q ≤ dist p0 z + dist z q := dist_triangle _ _ _
      _ ≤ s * R + 6 * ell B m := by rw [dist_comm, hdz]; linarith
      _ ≤ 12 * ell B m := by nlinarith
  have h6 : Nbd B (5 * ell B m) ⊆ Nbd B (6 * ell B m) := Nbd_mono (by linarith)
  have hzA' : z ∉ edgeSetP (newVF B m) := by
    intro h
    unfold edgeSetP at h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    have h2 : 2 ≤ nn B m := by have := nn_ge B m; omega
    have hz' : z ∈ edg B m i.val := by
      show z ∈ segment ℝ (newV B m i.val) (newV B m (nx (nn B m) i.val))
      rw [← fin_val_succ h2 i]; exact hi
    rcases edg_sub H hN i.isLt hz' with h1 | h1
    · exact hzA h1
    · exact hfar (h6 h1)
  have hT : ∀ j', j' < m → z ∉ edgeSetP (trapB H j').v := fun j' hj' h => hfar (h6 (trap_edge_near H hj' h))
  have hout : ∀ j' ∈ Finset.range m, windP (trapB H j').v z = 0 := by
    intro j' hj'
    apply windP_trap_outside
    exact fun hc => hfar (Tcar_near H (Finset.mem_range.mp hj') hc)
  refine ⟨z, hzA', ?_⟩
  have := wind_strip H hzA hzA' hT
  rw [Finset.sum_eq_zero hout, add_zero, hw] at this
  exact this.symm

theorem shoe_newVF_pos (H : RedOK B y t m) (hN : B.N = M + 3) (hM : 0 < M)
    (hS : ∀ z : Plane, (∃ p ∈ segment ℝ (B.P.v 0) (B.P.v 1), dist z p ≤ 12 * ell B m) → z ∉ Kset B M)
    (P : SimpleLoop (nn B m)) (hP : P.v = newVF B m) : 0 < shoe P.v := by
  have h4 : 4 ≤ nn B m := by have := nn_ge B m; have := H.hm; omega
  obtain ⟨z, hz, hw1⟩ := windP_newVF_one H hN hM hS
  rw [← hP] at hz hw1
  have hinj := inj_simple P h4
  obtain ⟨σ, hσ, hd⟩ := Erdos634.Draft.LaczFormal.WN.simple_wind_dichotomy_plane (simplePolyP_of_loop P) hinj P.three_le
  have hσ1 : σ = 1 := by
    rcases hd z hz with h | h
    · rw [hw1] at h; norm_num at h
    · rw [hw1] at h; exact h.symm
  subst hσ1
  exact shoe_pos_of_W01' P.three_le P hinj (fun w hw => hd w hw)

end

end Erdos634.Draft.Wk52
