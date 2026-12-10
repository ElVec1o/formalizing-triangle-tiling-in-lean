import Erdos634.Draft.Wk50E5

/-!
# Wk50E6: the unchanged corners and the two corners with a moved end point (DCG 19 Lemma 7, atom R3b)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
* `corner_of_copy`: for `k >= 2 m` the vertex of `A'` is the vertex `i = k + 2 - 2 m` of `B`; if the corner angle equals `intAngle B i`, the corner satisfies `CornerOK`
  (the class bit is `(y :: t)[k - 2m]`, read off `B.cl = false :: true :: y :: t`).
* `corner_D` (`k = 2m`, vertex `V_2`): the previous neighbour `U_2` lies on the ray `V_2 V_1` (`c4`), so the angle is that of `B` (`intAngle3_ray`).
* `corner_E` (`2m < k`, `k + 1 < nn`): all three vertices are those of `B`.
* `corner_F` (`k = nn - 1`, vertex `V_{N-1}`): the next neighbour `U_1` lies on the ray `V_{N-1} V_0` (`c3`).
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49

theorem cl_getq {γ δ : ℝ} (B : PolyA γ δ) {i : ℕ} (hi : i < B.N) :
    B.cl[i]? = some (decide (intAngle B.P.v (i : Fin B.N) = δ ∨ intAngle B.P.v (i : Fin B.N) = δ + Real.pi)) := by
  simp only [PolyA.cl, List.getElem?_ofFn]
  rw [dif_pos hi]
  have : (⟨i, hi⟩ : Fin B.N) = (i : Fin B.N) := Fin.ext (by simp [Fin.val_natCast, Nat.mod_eq_of_lt hi])
  rw [this]; rfl

theorem corner_of_copy {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) {k a b : ℕ}
    (hk : 2 * m ≤ k) (hi : k + 2 - 2 * m < B.N)
    (heq : intAngle3 (newV B m a) (newV B m k) (newV B m b) = intAngle B.P.v ((k + 2 - 2 * m : ℕ) : Fin B.N)) :
    CornerOK B m y t k a b := by
  unfold CornerOK
  rw [heq]
  refine ⟨B.adm.ang _, ?_⟩
  have h1 := cl_getq B hi
  rw [H.hcl] at h1
  have e : k + 2 - 2 * m = (k - 2 * m) + 1 + 1 := by omega
  rw [e] at h1
  simp only [List.getElem?_cons_succ] at h1
  rw [List.getElem?_append_right (by rw [blk_len]; omega), blk_len]
  rw [h1]
  simp only [e]

theorem corner_D {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    CornerOK B m y t (2 * m) (2 * m - 1) (2 * m + 1) := by
  have hm := H.hm
  have hN := four_le B
  have hcl := congrArg List.length H.hcl
  simp only [PolyA.cl, List.length_ofFn, List.length_cons] at hcl
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have c4 := (frame_data H).2.2.2
  obtain ⟨ρ, hρ, hr⟩ := c4
  have e0 : newV B (j + 1) (2 * (j + 1) - 1) = zW (B.P.v 0) (uB B γ) (‖eB B‖ / ((j + 1 : ℕ) : ℝ)) γ (j + 1) := by
    have := newV_zig_odd B (m := j + 1) (j := j) (by omega)
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; exact this
  have e1 : newV B (j + 1) (2 * (j + 1)) = vN B 2 := by
    rw [newV_ge B (by omega), show 2 * (j + 1) + 2 - 2 * (j + 1) = 2 by omega]
  have e2 : newV B (j + 1) (2 * (j + 1) + 1) = vN B 3 := by
    rw [newV_ge B (by omega), show 2 * (j + 1) + 1 + 2 - 2 * (j + 1) = 3 by omega]
  apply corner_of_copy H (by omega) (by omega)
  rw [e0, e1, e2, show 2 * (j + 1) + 2 - 2 * (j + 1) = 2 by omega]
  rw [intAngle_vN B (i := 2) (by omega)]
  rw [← vN_two B] at hr
  have := intAngle3_ray (vN B (2 - 1)) (vN B 2) (vN B (2 + 1)) (zW (B.P.v 0) (uB B γ) (‖eB B‖ / ((j + 1 : ℕ) : ℝ)) γ (j + 1))
    (vN B (2 + 1)) hρ one_pos (by rw [hr, vN_one]) (by simp)
  exact this

theorem corner_E {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) {k : ℕ}
    (hk : 2 * m < k) (hk2 : k + 1 < nn B m) :
    CornerOK B m y t k (k - 1) (k + 1) := by
  have hN := four_le B
  have hn : nn B m = B.N - 2 + 2 * m := rfl
  apply corner_of_copy H (by omega) (by omega)
  rw [newV_ge B (by omega), newV_ge B (by omega), newV_ge B (by omega)]
  rw [intAngle_vN B (i := k + 2 - 2 * m) (by omega)]
  rw [show k - 1 + 2 - 2 * m = k + 2 - 2 * m - 1 by omega, show k + 1 + 2 - 2 * m = k + 2 - 2 * m + 1 by omega]

theorem corner_F {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    CornerOK B m y t (nn B m - 1) (nn B m - 2) 0 := by
  have hm := H.hm
  have hN := four_le B
  have hn : nn B m = B.N - 2 + 2 * m := rfl
  obtain ⟨ρ, hρ, hr⟩ := (frame_data H).2.2.1
  have e0 : newV B m 0 = zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0 := by
    have := newV_zig_even B (m := m) (j := 0) (by omega); simpa using this
  have ei : nn B m - 1 + 2 - 2 * m = B.N - 1 := by omega
  apply corner_of_copy H (by omega) (by omega)
  rw [newV_ge B (by omega), newV_ge B (by omega), e0, ei, show nn B m - 2 + 2 - 2 * m = B.N - 1 - 1 by omega]
  rw [intAngle_vN B (i := B.N - 1) (by omega)]
  have hb : B.N - 1 + 1 = B.N := by omega
  rw [hb, vN_N]
  rw [← vN_N_sub_one B] at hr
  have := intAngle3_ray (vN B (B.N - 1 - 1)) (vN B (B.N - 1)) (B.P.v 0) (vN B (B.N - 1 - 1))
    (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0) one_pos hρ (by simp) (by rw [hr])
  exact this

end Erdos634.Draft.Wk50
