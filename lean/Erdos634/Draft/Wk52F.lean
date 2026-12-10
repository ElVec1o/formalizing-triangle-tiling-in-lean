import Erdos634.Draft.Wk52E

/-!
# Wk52F: the edges of the reduced polygon by index family (DCG 19 Lemma 7, atom R5s, part F)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`edg B m k = [newV k, newV (nx n k)]` with `n = nn B m = M + 1 + 2 m` (`N = M + 3`) is the `k`-th edge of `A'` as a natural-index object.  The four families:
`edg_Z` (`k + 1 < 2m`: the zig-zag edge `ZE`), `edg_E2` (`k = 2m - 1`), `edg_K` (`k = 2m + x`, `x < M`: `KE B x`), `edg_E4` (`k = n - 1`: wraps to `newV 0 = zg 0`).
-/

namespace Erdos634.Draft.Wk52

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m M : ℕ}

/-- the `k`-th edge of the reduced polygon -/
def edg (B : PolyA γ δ) (m k : ℕ) : Set Plane := segment ℝ (newV B m k) (newV B m (nx (nn B m) k))

theorem nn_eq (hN : B.N = M + 3) : nn B m = M + 1 + 2 * m := by unfold nn; omega

theorem nx_lt' {k : ℕ} (h : k + 1 < nn B m) : nx (nn B m) k = k + 1 := by unfold nx; rw [if_pos h]

theorem nx_last' (B : PolyA γ δ) (m : ℕ) : nx (nn B m) (nn B m - 1) = 0 := by
  have := nn_ge B m
  unfold nx; rw [if_neg (by omega)]

theorem edg_Z (hN : B.N = M + 3) {k : ℕ} (hk : k + 1 < 2 * m) : edg B m k = ZE B m k := by
  have h1 : k + 1 < nn B m := by rw [nn_eq hN]; omega
  unfold edg ZE
  rw [nx_lt' h1, newV_zg B (by omega), newV_zg B hk]

theorem edg_E2 (hN : B.N = M + 3) (hm : 1 ≤ m) : edg B m (2 * m - 1) = E2 B m := by
  have h1 : 2 * m - 1 + 1 < nn B m := by rw [nn_eq hN]; omega
  unfold edg E2
  rw [nx_lt' h1, newV_zg B (by omega), show 2 * m - 1 + 1 = 2 * m by omega, newV_ge B (le_refl _),
    show 2 * m + 2 - 2 * m = 2 by omega]
  rw [vN_two B]

theorem edg_K (hN : B.N = M + 3) {x : ℕ} (hx : x < M) : edg B m (2 * m + x) = KE B x := by
  have h1 : 2 * m + x + 1 < nn B m := by rw [nn_eq hN]; omega
  unfold edg KE
  rw [nx_lt' h1, newV_ge B (by omega), newV_ge B (by omega),
    show 2 * m + x + 2 - 2 * m = x + 2 by omega, show 2 * m + x + 1 + 2 - 2 * m = x + 3 by omega]

theorem edg_E4 (hN : B.N = M + 3) (hm : 1 ≤ m) : edg B m (nn B m - 1) = E4 B m := by
  have hn := nn_eq (m := m) hN
  unfold edg E4
  rw [nx_last' B m, newV_ge B (by omega), show nn B m - 1 + 2 - 2 * m = M + 2 by omega, vN_pred B hN,
    newV_zg B (by omega)]

end

end Erdos634.Draft.Wk52
