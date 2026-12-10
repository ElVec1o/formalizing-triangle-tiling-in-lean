import Erdos634.Draft.Wk62G

/-!
# Wk62H: DCG 19 Theorem 3, Case I: the winding identity for the placed fan, `windP A = windP A' + windP C` (atom T3-3c, application)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
`seg_pt`: points of the base line between two base points lie on the segment.  `wind_fan`: with the placement hypotheses of `fan_surgery_loop` (base of the fan inside the side `[O + d u, O - d u]`)
and `g` the vertex list of the extended loop `P'`: for `z` off the side and off the chain edges, `windP P.v z = windP g z + windP (CL h hu O).v z`, where `CL h hu O` is the simple loop of the convex fan polygon `C`.
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.LaczFormal.WN (windP)
open Erdos634.Draft.Wk52 (fin_cast_val)
open Erdos634.Draft.Wk61 Real FanDat

theorem seg_pt (u O : Plane) {a x e : ℝ} (hx1 : e ≤ x) (hx2 : x ≤ a) :
    fpt O u x 0 ∈ segment ℝ (fpt O u a 0) (fpt O u e 0) := by
  rcases (hx1.trans hx2).lt_or_eq with hlt | heq
  · have hpos : 0 < a - e := by linarith
    have hd2 : (a - e) ≠ 0 := hpos.ne'
    refine ⟨(x - e) / (a - e), (a - x) / (a - e), div_nonneg (by linarith) hpos.le,
      div_nonneg (by linarith) hpos.le, by field_simp; ring, ?_⟩
    unfold fpt
    match_scalars <;> field_simp <;> ring
  · have : x = a := by linarith
    have : e = a := by linarith
    subst this
    have hx : x = e := by linarith
    rw [hx]; simpa using left_mem_segment ℝ (fpt O u e 0) (fpt O u e 0)

section
variable {n : ℕ} [NeZero n] {k : ℕ} {γ l c : ℝ}

theorem chain_row_ends (P : SimpleLoop n) (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {d : ℝ} (hd : 0 < d)
    (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0)
    (hb : bb c l γ < d) (hrb : rho c l γ ^ k * bb c l γ < d) :
    chainW h hu O 0 ∈ segment ℝ (vNP P (n - 1)) (vNP P 0) ∧
      chainW h hu O (k + 1) ∈ segment ℝ (chainW h hu O 0) (vNP P 0) := by
  have hbp := h.bb_pos
  have hq := rhob_pos h
  have hW0 : chainW h hu O 0 = fpt O u (rho c l γ ^ k * bb c l γ) 0 := by
    rw [chain_pt h hu O (by omega), Nat.sub_zero, vx_last, vy_last, neg_neg]
  have hWl : chainW h hu O (k + 1) = fpt O u (-bb c l γ) 0 := by
    rw [chain_pt h hu O le_rfl, Nat.sub_self, vx_zero, vy_zero]
  rw [← vNP_n0, hv0, hvn]
  refine ⟨?_, ?_⟩
  · rw [hW0]; exact seg_pt u O (by linarith) hrb.le
  · rw [hWl, hW0]; exact seg_pt u O (by linarith) (by linarith)

theorem CL_v (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) (i : Fin (k + 2)) :
    (CL h hu O).v i = chainW h hu O (k + 1 - i.val) := by
  unfold chainW
  have e : k + 1 - (k + 1 - i.val) = i.val := by have := i.isLt; omega
  rw [e]
  unfold vNP
  rw [Fin.cast_val_eq_self]

theorem wind_fan (P : SimpleLoop n) (hn3 : 3 ≤ n) (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {d : ℝ} (hd : 0 < d)
    (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0)
    (hb : bb c l γ < d) (hrb : rho c l γ ^ k * bb c l γ < d)
    (g : Fin (n + k + 2) → Plane) (hg : ∀ j : Fin (n + k + 2), g j = extVL P (chainW h hu O) j.val)
    {z : Plane} (hzA : z ∉ segment ℝ (vNP P (n - 1)) (vNP P 0))
    (hzc : ∀ j, j ≤ k → z ∉ segment ℝ (chainW h hu O j) (chainW h hu O (j + 1))) :
    windP P.v z = windP g z + windP (CL h hu O).v z := by
  obtain ⟨m1, m2⟩ := chain_row_ends P h hu O hd hv0 hvn hb hrb
  exact wind_extL hn3 P (M := k) (chainW h hu O) g hg (CL h hu O).v (fun i => CL_v h hu O i) m1 m2 hzA hzc

end

end Erdos634.Draft.Wk62
