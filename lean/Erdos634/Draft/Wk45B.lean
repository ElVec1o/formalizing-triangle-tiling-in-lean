import Mathlib
import Erdos634.Draft.Wk45A

/-!
# Wk45B: `loopRegion (convLoop P) = P.carrier` (the region bounded by a strictly convex polygon is its half-plane carrier) (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14: "P a polygon" for a convex polygon), Beeson-Zhang (corpus machinery: `wind_zero_of_halfplane`, `twP_out_aux` pattern).

* `windP_zero_beyond`: if all vertices of a loop satisfy `0 <= oriP u w (p j)` and `oriP u w z < 0`, then `windP p z = 0` (generalises `twP_out_aux` from a triangle to any loop).
* `windP_pos_inside`: if `0 < oriP (p i) (p (i+1)) z` for all `i` then `0 < windP p z` (every `angStep` lies in `(0, pi)`; no integrality needed).
* `loopRegion_convLoop`: `loopRegion (convLoop P) = P.carrier`.  `carrier_sub_closure_open`: the closed carrier is the closure of the strictly-left open set (centroid argument).
-/

namespace Erdos634.Draft.Wk45B

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep sideFn wind_zero_of_halfplane edgeSetP)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

theorem windP_zero_beyond {n : ℕ} [NeZero n] (p : Fin n → Plane) (u w z : Plane) (huw : u ≠ w)
    (hp : ∀ j, 0 ≤ oriP u w (p j)) (hz : oriP u w z < 0) : windP p z = 0 := by
  have hne : tC w - tC u ≠ 0 := by
    intro h0
    exact huw (Erdos634.Draft.LaczFormal.WN.toC.injective (sub_eq_zero.mp h0)).symm
  set e := tC w - tC u with he
  set N := Complex.normSq e with hN
  have hNpos : 0 < N := Complex.normSq_pos.mpr hne
  set δ : ℝ := - oriP u w z / N with hδ
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos (by linarith) hNpos
  set a : ℂ := tC u - (δ : ℂ) * Complex.I * e with ha
  have hsf : ∀ y : Plane, sideFn a e (tC y) = oriP u w y / N + δ := by
    intro y
    unfold sideFn
    have : (tC y - a) / e = (tC y - tC u) / e + (δ : ℂ) * Complex.I := by
      rw [ha]; field_simp; ring
    rw [this, Complex.add_im]
    have h1 := sf_eq u w y
    have : ((tC y - tC u) / e).im = oriP u w y / N := by
      rw [eq_div_iff hNpos.ne']; exact h1
    rw [this]; simp
  show wind (fun i => tC (p i)) (tC z) = 0
  apply wind_zero_of_halfplane _ a e hne
  · intro i
    rw [hsf]
    have : 0 ≤ oriP u w (p i) / N := div_nonneg (hp i) hNpos.le
    linarith
  · rw [hsf z, hδ]; field_simp; linarith

theorem windP_pos_inside {n : ℕ} [NeZero n] (p : Fin n → Plane) (z : Plane)
    (hz : ∀ i, 0 < oriP (p i) (p (i + 1)) z) : 0 < windP p z := by
  unfold windP wind turnSum
  have hπ := Real.pi_pos
  apply div_pos _ (by positivity)
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  unfold angStep
  have hne : tC (p i) - tC z ≠ 0 := by
    intro h0
    have : p i = z := Erdos634.Draft.LaczFormal.WN.toC.injective (sub_eq_zero.mp h0)
    have h := hz i
    rw [this] at h
    rw [oriP_self_left] at h
    exact lt_irrefl _ h
  have hNpos : 0 < Complex.normSq (tC (p i) - tC z) := Complex.normSq_pos.mpr hne
  have h1 := sf_eq z (p i) (p (i + 1))
  have h2 : oriP z (p i) (p (i + 1)) = oriP (p i) (p (i + 1)) z := by unfold oriP; ring
  rw [h2] at h1
  have him : 0 < ((tC (p (i + 1)) - tC z) / (tC (p i) - tC z)).im := by
    by_contra hh
    push Not at hh
    have := mul_nonpos_of_nonpos_of_nonneg hh hNpos.le
    have h3 := hz i
    linarith
  have hnn : 0 ≤ Complex.arg ((tC (p (i + 1)) - tC z) / (tC (p i) - tC z)) := Complex.arg_nonneg_iff.mpr him.le
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    have := Complex.arg_eq_zero_iff.mp h.symm
    linarith [this.2]

section
variable {M : ℕ} [NeZero M] (P : ConvPoly M)

theorem edge_ne (i : Fin M) : P.v i ≠ P.v (i + 1) := by
  intro h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ConvPoly.fin_facts P.three_le i
  have := Erdos634.Draft.Wk45A.left_oriP P f2 f3
  rw [← h] at this
  unfold oriP at this
  simp at this

theorem mem_carrier_iff (x : Plane) : x ∈ P.carrier ↔ ∀ i : Fin M, 0 ≤ oriP (P.v i) (P.v (i + 1)) x := by
  show (∀ i : Fin M, 0 ≤ cross2 (P.v (i + 1) - P.v i) (x - P.v i)) ↔ _
  constructor
  · intro h i
    have := h i
    simp only [cross2, PiLp.sub_apply] at this
    unfold oriP
    linarith
  · intro h i
    have := h i
    unfold oriP at this
    simp only [cross2, PiLp.sub_apply]
    linarith

theorem windP_out (z : Plane) (hz : z ∉ P.carrier) : windP (Erdos634.Draft.Wk45A.convLoop P).v z = 0 := by
  rw [mem_carrier_iff] at hz
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  apply windP_zero_beyond _ (P.v i) (P.v (i + 1)) z (edge_ne P i) _ hi
  intro j
  by_cases h1 : j = i
  · rw [h1]; show 0 ≤ oriP (P.v i) (P.v (i + 1)) (P.v i); rw [oriP_self_left]
  by_cases h2 : j = i + 1
  · rw [h2]; show 0 ≤ oriP (P.v i) (P.v (i + 1)) (P.v (i + 1)); rw [oriP_self_right]
  · exact (Erdos634.Draft.Wk45A.left_oriP P h1 h2).le

theorem oriP_centroid (u w : Plane) :
    oriP u w (mkPt ((∑ j : Fin M, P.v j 0) / M) ((∑ j : Fin M, P.v j 1) / M)) * M = ∑ j : Fin M, oriP u w (P.v j) := by
  have hM : (M : ℝ) ≠ 0 := by
    have : 0 < M := Nat.pos_of_neZero M
    exact_mod_cast this.ne'
  unfold oriP
  simp only [mkPt_zero, mkPt_one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem centroid_strict (i : Fin M) :
    0 < oriP (P.v i) (P.v (i + 1)) (mkPt ((∑ j : Fin M, P.v j 0) / M) ((∑ j : Fin M, P.v j 1) / M)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ConvPoly.fin_facts P.three_le i
  have h := oriP_centroid P (P.v i) (P.v (i + 1))
  have hs : 0 < ∑ j : Fin M, oriP (P.v i) (P.v (i + 1)) (P.v j) := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i + 2, Finset.mem_univ _, ?_⟩
    · by_cases h1 : j = i
      · rw [h1, oriP_self_left]
      by_cases h2 : j = i + 1
      · rw [h2, oriP_self_right]
      · exact (Erdos634.Draft.Wk45A.left_oriP P h1 h2).le
    · exact Erdos634.Draft.Wk45A.left_oriP P f2 f3
  rw [← h] at hs
  exact (mul_pos_iff_of_pos_right hMpos).mp hs

/-- the open set of points strictly left of every edge -/
def openC : Set Plane := {x | ∀ i : Fin M, 0 < oriP (P.v i) (P.v (i + 1)) x}

theorem openC_sub_S : openC P ⊆ {z | z ∉ edgeSetP (Erdos634.Draft.Wk45A.convLoop P).v ∧
    windP (Erdos634.Draft.Wk45A.convLoop P).v z ≠ 0} := by
  intro x hx
  refine ⟨fun hE => ?_, (windP_pos_inside P.v x hx).ne'⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hE
  have := oriP_seg_zero _ _ _ hi
  have h := hx i
  change 0 < oriP (P.v i) (P.v (i + 1)) x at h
  change oriP (P.v i) (P.v (i + 1)) x = 0 at this
  linarith

theorem carrier_sub_closure_open : P.carrier ⊆ closure (openC P) := by
  intro x hx
  rw [mem_carrier_iff] at hx
  set c : Plane := mkPt ((∑ j : Fin M, P.v j 0) / M) ((∑ j : Fin M, P.v j 1) / M) with hc
  let f : ℝ → Plane := fun t => (1 - t) • x + t • c
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = x := by simp [f]
  have hlim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have := hf.tendsto 0
    rw [hf0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht i
  have e := Erdos634.Draft.Wk45A.oriP_comb (P.v i) (P.v (i + 1)) x c (1 - t) t (by ring)
  show 0 < oriP (P.v i) (P.v (i + 1)) ((1 - t) • x + t • c)
  rw [e]
  have h1 := hx i
  have h2 := centroid_strict P i
  have := mul_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) h1
  have := mul_pos ht.1 h2
  linarith

/-- **The region bounded by a strictly convex polygon (as a `SimpleLoop`) is its half-plane carrier.** -/
theorem loopRegion_convLoop : loopRegion (Erdos634.Draft.Wk45A.convLoop P) = P.carrier := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (Erdos634.Draft.Wk42B.carrier_closed P)
    rintro z ⟨_, hw⟩
    by_contra hz
    exact hw (windP_out P z hz)
  · intro x hx
    exact closure_mono (openC_sub_S P) (carrier_sub_closure_open P hx)

end

end Erdos634.Draft.Wk45B

#print axioms Erdos634.Draft.Wk45B.windP_zero_beyond
#print axioms Erdos634.Draft.Wk45B.windP_pos_inside
#print axioms Erdos634.Draft.Wk45B.loopRegion_convLoop
