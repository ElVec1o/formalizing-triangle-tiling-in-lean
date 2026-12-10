import Erdos634.Draft.Wk50E3

/-!
# Wk50E4: the reduced polygon on `Fin n'` and its neighbour bookkeeping (DCG 19 Lemma 7, atom R2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`nn B m = N - 2 + 2 m` is the number of vertices of `A'`; `newVF B m : Fin (nn B m) -> Plane`; `ang_newVF_eq` gives the corner at each index through `newV` of the cyclic neighbours;
`newV_lt`, `newV_ge`, `zig_even`, `zig_odd`, `intAngle_vN` and the `vN` identities are the case tools of `Wk50E5`.
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49

theorem four_le {γ δ : ℝ} (B : PolyA γ δ) : 4 ≤ B.N := by
  have h3 : 3 ≤ B.N := B.P.three_le
  have h := B.adm.half
  omega

/-- the number of vertices of the reduced polygon -/
def nn {γ δ : ℝ} (B : PolyA γ δ) (m : ℕ) : ℕ := B.N - 2 + 2 * m

theorem nn_ge {γ δ : ℝ} (B : PolyA γ δ) (m : ℕ) : 2 + 2 * m ≤ nn B m := by
  have := four_le B
  unfold nn; omega

instance {γ δ : ℝ} (B : PolyA γ δ) (m : ℕ) : NeZero (nn B m) := ⟨by have := nn_ge B m; omega⟩

/-- the vertex function of the reduced polygon -/
noncomputable def newVF {γ δ : ℝ} (B : PolyA γ δ) (m : ℕ) : Fin (nn B m) → Plane := fun j => newV B m j.val

theorem ang_newVF_eq {γ δ : ℝ} (B : PolyA γ δ) (m : ℕ) (j : Fin (nn B m)) :
    intAngle (newVF B m) j = intAngle3 (newV B m (if j.val = 0 then nn B m - 1 else j.val - 1)) (newV B m j.val)
      (newV B m (if j.val + 1 < nn B m then j.val + 1 else 0)) := by
  have h2 : 2 ≤ nn B m := by have := nn_ge B m; omega
  rw [intAngle_eq]
  show intAngle3 (newV B m (j - 1).val) (newV B m j.val) (newV B m (j + 1).val) = _
  rw [fin_pv h2, fin_nx h2]

theorem newV_lt {γ δ : ℝ} (B : PolyA γ δ) {m k : ℕ} (hk : k < 2 * m) :
    newV B m k = zig (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ k := by
  unfold newV; rw [if_pos hk]; rfl

theorem newV_ge {γ δ : ℝ} (B : PolyA γ δ) {m k : ℕ} (hk : 2 * m ≤ k) : newV B m k = vN B (k + 2 - 2 * m) := by
  unfold newV; rw [if_neg (by omega)]

theorem zig_even (V0 u : Plane) (ℓ γ : ℝ) (j : ℕ) : zig V0 u ℓ γ (2 * j) = zX V0 u ℓ γ j := by
  unfold zig
  rw [if_pos (by omega)]
  congr 1; omega

theorem zig_odd (V0 u : Plane) (ℓ γ : ℝ) (j : ℕ) : zig V0 u ℓ γ (2 * j + 1) = zW V0 u ℓ γ (j + 1) := by
  unfold zig
  rw [if_neg (by omega)]
  congr 1; omega

theorem vN_succ {γ δ : ℝ} (B : PolyA γ δ) (i : ℕ) : vN B (i + 1) = B.P.v ((i : Fin B.N) + 1) := by
  unfold vN; rw [Nat.cast_add_one]

theorem intAngle_vN {γ δ : ℝ} (B : PolyA γ δ) {i : ℕ} (hi : 1 ≤ i) :
    intAngle B.P.v (i : Fin B.N) = intAngle3 (vN B (i - 1)) (vN B i) (vN B (i + 1)) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [intAngle_eq]
  simp only [Nat.add_sub_cancel]
  have e1 : ((i' + 1 : ℕ) : Fin B.N) - 1 = (i' : Fin B.N) := by rw [Nat.cast_add_one]; abel
  rw [e1, vN_succ B i', vN_succ B (i' + 1)]
  unfold vN
  rw [Nat.cast_add_one]

theorem vN_N {γ δ : ℝ} (B : PolyA γ δ) : vN B B.N = B.P.v 0 := by
  unfold vN
  congr 1
  ext
  simp [Fin.val_natCast]

theorem vN_N_sub_one {γ δ : ℝ} (B : PolyA γ δ) : vN B (B.N - 1) = B.P.v (0 - 1) := by
  have h : ((B.N - 1 : ℕ) : Fin B.N) = 0 - 1 := by
    have := four_le B
    have e : ((B.N - 1 : ℕ) : Fin B.N) + 1 = 0 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      ext; simp [Fin.val_natCast]
    exact eq_sub_of_add_eq e
  unfold vN; rw [h]

theorem vN_one {γ δ : ℝ} (B : PolyA γ δ) : vN B 1 = B.P.v 1 := by
  unfold vN; rw [Nat.cast_one]

theorem vN_two {γ δ : ℝ} (B : PolyA γ δ) : vN B 2 = B.P.v (1 + 1) := by
  unfold vN; rw [one_add_one_eq_two]; rfl

end Erdos634.Draft.Wk50
