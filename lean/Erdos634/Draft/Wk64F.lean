import Erdos634.Draft.Wk64E

/-!
# Wk64F: DCG 19 Theorem 3, Case II: the spiral polygon `D` is counterclockwise and its region is decomposed into the `k` trapezoids (atom T3-2c-b CLOSED)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II (the print asserts the decomposition of the spiral polygon without proof).
For `DD h gamma l c` (`k = 2h+1`, `k gamma = 2 pi`, `0 < l <= c`), `u` a unit vector, `O` a point and `P : SimpleLoop (2h+3)` the loop of `Wk63.D_loop` (`P.v j = fpt O u (vD j)`):
* **`D_shoe_pos`**: `0 < shoe P.v` (`D` is counterclockwise in the plane, listed from `S_2`);
* **`D_W01`**: the winding numbers of `P.v` are in `{0,1}`;
* **`D_trapDec`**: `TrapDec gamma delta (Reg P.v) k` for every `delta`: `Reg D` is the union of the `k` trapezoids `T_{m+1} = w^m T_1`, with pairwise disjoint interiors
  (disjointness is a consequence of `W01 D` and the winding identity `Wk64E.wind_D`, not of a sector argument).
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Erdos634.Draft.Wk63 Real FanDat
open Erdos634.Draft.Wk25Shoe (shoe cc cc_anti)
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec IsSymTrap cotR trapCoords frImg)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk52 (inj_simple)

theorem isSymTrap_trapQ4' {γ δ : ℝ} {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c : ℝ} (h : TDat a c γ) :
    IsSymTrap γ δ (trapQ4 hu V h).carrier := by
  rw [trapQ4_carrier_eq hu V h]
  refine ⟨V, u, vv u, a, c * Real.sin γ, cotR γ, hu, norm_vv' hu, Erdos634.Draft.Wk53.inner_u_vv hu, Or.inl rfl, mul_pos h.hc h.hs, h.ha, ?_, rfl⟩
  have : a - 2 * (c * Real.sin γ) * cotR γ = a - 2 * c * Real.cos γ := by
    have hs0 := h.hs.ne'
    unfold cotR; field_simp
  rw [this]; exact h.ht

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
variable (P : SimpleLoop (2 * h + 3))
  (hP : P.v = fun j : Fin (2 * h + 3) => fpt O u (vD h c l γ j.val).1 (vD h c l γ j.val).2)

include H hu hP in
theorem D_shoe_pos : 0 < shoe P.v := by
  rw [shoe_D H hu O P hP]
  refine Finset.sum_pos (fun m _ => ?_) ⟨0, Finset.mem_range.2 (by have := H.hh; omega)⟩
  exact Erdos634.Draft.Wk45A.shoe_pos (Tq H hu O m)

include H hu hP in
theorem D_W01 : W01 P.v := by
  have hh := H.hh
  exact Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (by omega) P (inj_simple P (by omega)) (D_shoe_pos H hu O P hP)

theorem Reg_Tq (m : ℕ) (H : DD h γ l c) (hu : ‖u‖ = 1) (O : Plane) : Reg (Tq H hu O m).v = (Tq H hu O m).carrier :=
  Erdos634.Draft.Wk45B.loopRegion_convLoop (Tq H hu O m)

include H hu hP in
theorem D_trapDec (δ : ℝ) : TrapDec γ δ (Reg P.v) (2 * h + 1) := by
  have hh := H.hh
  have hf := D_W01 H hu O P hP
  have hg : ∀ m ∈ Finset.range (2 * h + 1), W01 (Tq H hu O m).v := fun m _ =>
    W01_trapQ4 (norm_aV hu ((m : ℝ) * γ)) (fpt O u (Qv c l γ m).1 (Qv c l γ m).2) (tdat H m)
  have hsum : ∀ z, z ∉ edgeSetP P.v → (∀ m ∈ Finset.range (2 * h + 1), z ∉ edgeSetP (Tq H hu O m).v) →
      windP P.v z = ∑ m ∈ Finset.range (2 * h + 1), windP (Tq H hu O m).v z :=
    fun z h1 h2 => wind_D H hu O P hP h1 h2
  have := transfer_fam γ δ P.v (Finset.range (2 * h + 1)) (fun m => (Tq H hu O m).v) hf hg hsum
    (fun m => (Tq H hu O m).carrier) (fun m _ => Reg_Tq m H hu O)
    (fun m _ => isSymTrap_trapQ4' (norm_aV hu ((m : ℝ) * γ)) (fpt O u (Qv c l γ m).1 (Qv c l γ m).2) (tdat H m))
  rwa [Finset.card_range] at this

end

end Erdos634.Draft.Wk64
