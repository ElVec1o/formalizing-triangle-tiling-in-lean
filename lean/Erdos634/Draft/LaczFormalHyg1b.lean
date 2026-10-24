import Mathlib
import Erdos634.Draft.LaczFormal4h

/-!
# Independent recomputation of the denominator bound `2100` used in DCG 19 (1998), Lemma 13

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 19 (1998), Lemma 13), Beeson, Beeson-Zhang.
Audit item A7 (2026-10-24).  In `LaczFormal4r` (`hDbound`) the bound `|D3 t u| <= 2100` for two rows with `t.c 0, u.c 0 <= 120`,
`t.c 1, u.c 1 <= 12`, `t.c 2, u.c 2 <= 5` is obtained from the six product bounds `60 + 600 + 1440`.  Here it is recomputed by a different route:
`D3` is affine in `(t.c 0, u.c 0)` for fixed other entries, so its extreme values over the box are attained with `t.c 0, u.c 0 in {0, 120}`;
those `4 * 13^2 * 6^2 = 24336` corner cases are decided by kernel reflection (`decide +kernel`, no `native_decide`), and the affine step is closed
by a convex-combination argument.  The exact maximum over the box is `1980 <= 2100` (also checked by a separate script over the same corner set).
-/

namespace Erdos634.Draft.LaczFormal4

namespace Hyg1b

/-- `D3` in coordinates. -/
def Dz (t0 t1 t2 u0 u1 u2 : ℤ) : ℤ := (t1 * u2 - t2 * u1) - (t0 * u2 - t2 * u0) + (t0 * u1 - t1 * u0)

theorem corners :
    ∀ t1 : ℕ, t1 < 13 → ∀ u1 : ℕ, u1 < 13 → ∀ t2 : ℕ, t2 < 6 → ∀ u2 : ℕ, u2 < 6 → ∀ a ∈ ([0, 120] : List ℕ),
      ∀ b ∈ ([0, 120] : List ℕ), |Dz (a : ℤ) (t1 : ℤ) (t2 : ℤ) (b : ℤ) (u1 : ℤ) (u2 : ℤ)| ≤ 1980 := by
  decide +kernel

theorem Dz_box {t0 t1 t2 u0 u1 u2 : ℕ} (h0 : t0 ≤ 120) (h0' : u0 ≤ 120) (h1 : t1 ≤ 12) (h1' : u1 ≤ 12)
    (h2 : t2 ≤ 5) (h2' : u2 ≤ 5) : |Dz t0 t1 t2 u0 u1 u2| ≤ 1980 := by
  have c00 := corners t1 (by omega) u1 (by omega) t2 (by omega) u2 (by omega) 0 (by simp) 0 (by simp)
  have c01 := corners t1 (by omega) u1 (by omega) t2 (by omega) u2 (by omega) 0 (by simp) 120 (by simp)
  have c10 := corners t1 (by omega) u1 (by omega) t2 (by omega) u2 (by omega) 120 (by simp) 0 (by simp)
  have c11 := corners t1 (by omega) u1 (by omega) t2 (by omega) u2 (by omega) 120 (by simp) 120 (by simp)
  simp only [Dz, abs_le] at c00 c01 c10 c11 ⊢
  have a0 : (0 : ℤ) ≤ 120 - (t0 : ℤ) := by omega
  have a1 : (0 : ℤ) ≤ (t0 : ℤ) := by omega
  have b0 : (0 : ℤ) ≤ 120 - (u0 : ℤ) := by omega
  have b1 : (0 : ℤ) ≤ (u0 : ℤ) := by omega
  obtain ⟨l00, r00⟩ := c00
  obtain ⟨l01, r01⟩ := c01
  obtain ⟨l10, r10⟩ := c10
  obtain ⟨l11, r11⟩ := c11
  constructor
  · nlinarith [mul_nonneg (mul_nonneg a0 b0) (sub_nonneg.2 l00), mul_nonneg (mul_nonneg a0 b1) (sub_nonneg.2 l01),
      mul_nonneg (mul_nonneg a1 b0) (sub_nonneg.2 l10), mul_nonneg (mul_nonneg a1 b1) (sub_nonneg.2 l11)]
  · nlinarith [mul_nonneg (mul_nonneg a0 b0) (sub_nonneg.2 r00), mul_nonneg (mul_nonneg a0 b1) (sub_nonneg.2 r01),
      mul_nonneg (mul_nonneg a1 b0) (sub_nonneg.2 r10), mul_nonneg (mul_nonneg a1 b1) (sub_nonneg.2 r11)]

/-- The bound used in `LaczFormal4r.hDbound`, in the identity coordinate order: `|D3 t u| <= 1980 <= 2100`. -/
theorem D3_box (t u : Row) (h0 : t.c 0 ≤ 120) (h0' : u.c 0 ≤ 120) (h1 : t.c 1 ≤ 12) (h1' : u.c 1 ≤ 12)
    (h2 : t.c 2 ≤ 5) (h2' : u.c 2 ≤ 5) : (D3 t u).natAbs ≤ 1980 ∧ (D3 t u).natAbs ≤ 2100 := by
  have h := Dz_box h0 h0' h1 h1' h2 h2'
  have e : D3 t u = Dz (t.c 0) (t.c 1) (t.c 2) (u.c 0) (u.c 1) (u.c 2) := by
    simp only [D3, Dz]
  rw [← e, abs_le] at h
  omega

end Hyg1b

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.Hyg1b.D3_box
