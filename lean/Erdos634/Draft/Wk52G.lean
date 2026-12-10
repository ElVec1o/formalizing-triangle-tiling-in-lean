import Erdos634.Draft.Wk52F

/-!
# Wk52G: the pair lemmas of the reduced polygon in index form (DCG 19 Lemma 7, atom R5s, part G)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
Each pair of edge families of `A'` (`edg B m k`, see Wk52F), with `n = nn B m = M + 1 + 2 m`:
* adjacent edges (`edg k ∩ edg (k+1) = {newV (k+1)}`): `adj_ZZ`, `adj_ZE2`, `adj_E2K`, `adj_KK`, `adj_KE4`, `adj_E4Z`;
* non-adjacent edges (`Disjoint (edg k) (edg l)`): `na_ZZ`, `na_ZE2`, `na_ZK`, `na_ZE4`, `na_E2K`, `na_E2E4`, `na_KK`, `na_KE4`.
-/

namespace Erdos634.Draft.Wk52

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m M : ℕ}

theorem cos_ne (H : RedOK B y t m) : Real.cos γ ≠ 0 :=
  cos_ne_zero_of_std H.std.1 (gamma_lt_pi H) H.std.2.2.2

theorem adj_ZZ (H : RedOK B y t m) (hN : B.N = M + 3) {k : ℕ} (hk : k + 2 < 2 * m) :
    edg B m k ∩ edg B m (k + 1) = {newV B m (k + 1)} := by
  rw [edg_Z hN (by omega : k + 1 < 2 * m), edg_Z hN (by omega : k + 1 + 1 < 2 * m), newV_zg B (by omega : k + 1 < 2 * m)]
  exact Zadj (uB_norm B) (B.P.v 0) (hh_pos H) k

theorem adj_ZE2 (H : RedOK B y t m) (hN : B.N = M + 3) {k : ℕ} (hk : k + 2 = 2 * m) :
    edg B m k ∩ edg B m (k + 1) = {newV B m (k + 1)} := by
  have e : k + 1 = 2 * m - 1 := by omega
  have hm := H.hm
  rw [edg_Z hN (by omega : k + 1 < 2 * m), e, edg_E2 hN hm, newV_zg B (by omega : 2 * m - 1 < 2 * m)]
  exact Z_E2_adj H hk

theorem adj_E2K (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) (hM : 0 < M) :
    edg B m (2 * m - 1) ∩ edg B m (2 * m - 1 + 1) = {newV B m (2 * m - 1 + 1)} := by
  have hm := H.hm
  have e : 2 * m - 1 + 1 = 2 * m + 0 := by omega
  rw [e, edg_E2 hN hm, edg_K hN hM]
  have e2 : newV B m (2 * m + 0) = B.P.v (1 + 1) := by
    rw [newV_ge B (by omega), show 2 * m + 0 + 2 - 2 * m = 2 by omega]; exact vN_two B
  rw [e2]
  exact E2_K0_adj H hN hS hM

theorem adj_KK (hN : B.N = M + 3) {x : ℕ} (hx : x + 1 < M) :
    edg B m (2 * m + x) ∩ edg B m (2 * m + x + 1) = {newV B m (2 * m + x + 1)} := by
  have e : 2 * m + x + 1 = 2 * m + (x + 1) := by ring
  rw [e, edg_K hN (by omega : x < M), edg_K hN hx, newV_ge B (by omega), show 2 * m + (x + 1) + 2 - 2 * m = x + 3 by omega]
  exact K_K_adj x

theorem adj_KE4 (H : RedOK B y t m) {M' : ℕ} (hN : B.N = M' + 1 + 3) (hS : SmallOK B m (M' + 1)) :
    edg B m (2 * m + M') ∩ edg B m (2 * m + M' + 1) = {newV B m (2 * m + M' + 1)} := by
  have hn := nn_eq (m := m) hN
  have e : 2 * m + M' + 1 = nn B m - 1 := by omega
  rw [e, edg_E4 hN H.hm, show nn B m - 1 = 2 * m + M' + 1 by omega, newV_ge B (by omega),
    show 2 * m + M' + 1 + 2 - 2 * m = M' + 1 + 2 by omega, vN_pred B hN, edg_K hN (by omega : M' < M' + 1)]
  exact K_E4_adj H hN hS

theorem adj_E4Z (H : RedOK B y t m) (hN : B.N = M + 3) :
    edg B m (nn B m - 1) ∩ edg B m 0 = {newV B m 0} := by
  have hm := H.hm
  rw [edg_E4 hN hm, edg_Z hN (by omega : 0 + 1 < 2 * m), newV_zg B (by omega : 0 < 2 * m), Set.inter_comm]
  exact Z0_E4_adj H

theorem na_ZZ (H : RedOK B y t m) (hN : B.N = M + 3) {k l : ℕ} (hkl : k + 2 ≤ l) (hl : l + 1 < 2 * m) :
    Disjoint (edg B m k) (edg B m l) := by
  rw [edg_Z hN (by omega : k + 1 < 2 * m), edg_Z hN hl]
  exact Zdisj (uB_norm B) (B.P.v 0) (ell_pos H) (hh_pos H) (cos_ne H) hkl

theorem na_ZE2 (H : RedOK B y t m) (hN : B.N = M + 3) {k : ℕ} (hk : k + 3 ≤ 2 * m) :
    Disjoint (edg B m k) (edg B m (2 * m - 1)) := by
  rw [edg_Z hN (by omega : k + 1 < 2 * m), edg_E2 hN H.hm]
  exact Z_E2_disj H hk

theorem na_ZK (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) {k x : ℕ} (hk : k + 1 < 2 * m) (hx : x < M) :
    Disjoint (edg B m k) (edg B m (2 * m + x)) := by
  rw [edg_Z hN hk, edg_K hN hx]
  exact (Z_K_disj H hS hk).mono_right (KE_sub hx)

theorem na_ZE4 (H : RedOK B y t m) (hN : B.N = M + 3) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 < 2 * m) :
    Disjoint (edg B m k) (edg B m (nn B m - 1)) := by
  rw [edg_Z hN hk, edg_E4 hN H.hm]
  exact Z_E4_disj H hk1

theorem na_E2K (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) {x : ℕ} (hx1 : 1 ≤ x) (hx : x < M) :
    Disjoint (edg B m (2 * m - 1)) (edg B m (2 * m + x)) := by
  rw [edg_E2 hN H.hm, edg_K hN hx]
  exact E2_K_disj H hN hS hx1 hx

theorem na_E2E4 (H : RedOK B y t m) (hN : B.N = M + 3) :
    Disjoint (edg B m (2 * m - 1)) (edg B m (nn B m - 1)) := by
  rw [edg_E2 hN H.hm, edg_E4 hN H.hm]
  exact E2_E4_disj H

theorem na_KK (hN : B.N = M + 3) {x x' : ℕ} (hxx : x + 2 ≤ x') (hx' : x' < M) :
    Disjoint (edg B m (2 * m + x)) (edg B m (2 * m + x')) := by
  rw [edg_K hN (by omega : x < M), edg_K hN hx']
  exact K_K_disj hN hx' hxx

theorem na_KE4 (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) {x : ℕ} (hx : x + 2 ≤ M) :
    Disjoint (edg B m (2 * m + x)) (edg B m (nn B m - 1)) := by
  rw [edg_K hN (by omega : x < M), edg_E4 hN H.hm]
  exact K_E4_disj H hN hS hx

end

end Erdos634.Draft.Wk52
