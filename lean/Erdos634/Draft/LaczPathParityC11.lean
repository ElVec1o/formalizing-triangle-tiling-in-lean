import Erdos634.Draft.LaczPathParityC10

/-!
# Path parity (K), chunk C11: interior points lie strictly inside the abscissa range; (S) from the vertex-parity hypothesis EV
(NOTE, UNAUDITED).  Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
`EVHyp D`: for every tile `i` and every abscissa `e` strictly inside its range, the number of tiles `j` below `i` with an endpoint of its
range at `e` is even.  This is the fan computation at a vertex and is NOT proved here.  `rk_parity_tile` applies C9.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

theorem interior_x_mem (T : Tri) {P : Plane} (hP : P ∈ interior T.carrier) : xlo T < P 0 ∧ P 0 < xhi T := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior P hP
  have hmem : ∀ δ : ℝ, |δ| < ε → P + δ • (EuclideanSpace.single 0 (1 : ℝ) : Plane) ∈ T.carrier := by
    intro δ hδ
    apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [norm_smul] using hδ
  constructor
  · by_contra h
    have h0 := (carrier_x_mem T (interior_subset hP)).1
    have e : P 0 = xlo T := le_antisymm (not_lt.1 h) h0
    have := (carrier_x_mem T (hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))).1
    simp at this; linarith
  · by_contra h
    have h0 := (carrier_x_mem T (interior_subset hP)).2
    have e : P 0 = xhi T := le_antisymm h0 (not_lt.1 h)
    have := (carrier_x_mem T (hmem (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith))).2
    simp at this; linarith

theorem xlo_lt_xhi (T : Tri) : xlo T < xhi T := by
  obtain ⟨P, hP⟩ := T.interior_nonempty
  have := interior_x_mem T hP
  linarith [this.1, this.2]

/-- the vertex-parity hypothesis (unproved): see header. -/
def EVHyp {N : ℕ} (D : Dissection N) : Prop :=
  ∀ i : Fin N, ∀ e ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)),
    Even (Finset.univ.filter (fun j : Fin N => Below (D.tile j) (D.tile i) ∧ (xlo (D.tile j) = e ∨ xhi (D.tile j) = e))).card

/-- a point is generic when its abscissa is no tile-range endpoint. -/
def GenericX {N : ℕ} (D : Dissection N) (t : ℝ) : Prop := ∀ j, t ≠ xlo (D.tile j) ∧ t ≠ xhi (D.tile j)

/-- number of tiles below tile `i` on the vertical line at `t`. -/
noncomputable def rkT {N : ℕ} (D : Dissection N) (i : Fin N) (t : ℝ) : ℕ :=
  rk (fun j => xlo (D.tile j)) (fun j => xhi (D.tile j)) (fun j i => Below (D.tile j) (D.tile i)) i t

theorem rkT_parity {N : ℕ} (D : Dissection N) (EV : EVHyp D) (i : Fin N) {t t' : ℝ}
    (ht : t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i))) (ht' : t' ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)))
    (g : GenericX D t) (g' : GenericX D t') : (rkT D i t : ZMod 2) = (rkT D i t' : ZMod 2) :=
  rk_parity_const (fun j => xlo (D.tile j)) (fun j => xhi (D.tile j)) (fun j => xlo_lt_xhi _)
    (fun j i => Below (D.tile j) (D.tile i)) i (fun e he => EV i e he) ht ht' g g'

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.rkT_parity
