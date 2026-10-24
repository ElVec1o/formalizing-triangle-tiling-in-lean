import Mathlib

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part S: admissible multipliers and the numerators of a conjugate triangle

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 23, p.299), Beeson-Zhang.

* `exists_adm`: for `M | 4n` and `m0` prime to `M` there is `m` prime to `4n` with `m = m0 (mod M)`
  (surjectivity of `(Z/4n)^x -> (Z/M)^x`).
* `rem_pos`, `two_rem_ne`: for `0 < a < n`, `2a != n`, `m` prime to `n`: `0 < (a m) mod n < n` and `2 ((a m) mod n) != n`.
* `conj_form`: if `n = d n'` and `a = c n'` then `(a m) mod n = n' ((c m0) mod d)` whenever `m = m0 (mod M)`, `d | M`.
-/

namespace Erdos634.Laczkovich.L23S

theorem exists_adm (n M m0 : ℕ) (hn : 0 < n) (hM : M ∣ 4 * n) (hcop : Nat.Coprime m0 M) :
    ∃ m : ℕ, m.Coprime (4 * n) ∧ m % M = m0 % M := by
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM (by omega)
  haveI : NeZero (4 * n) := ⟨by omega⟩
  haveI : NeZero M := ⟨by omega⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hM (ZMod.unitOfCoprime m0 hcop)
  refine ⟨(v : ZMod (4 * n)).val, ZMod.val_coe_unit_coprime v, ?_⟩
  have h1 : (((v : ZMod (4 * n)).val : ℕ) : ZMod M) = (m0 : ZMod M) := by
    have h2 := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hv
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, ZMod.coe_unitOfCoprime] at h2
    rw [← h2, ← ZMod.natCast_zmod_val (v : ZMod (4 * n))]
    simp [ZMod.castHom_apply]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1

theorem rem_pos {n a m : ℕ} (hn : 0 < n) (ha0 : 0 < a) (han : a < n) (hm : m.Coprime n) :
    0 < (a * m) % n ∧ (a * m) % n < n := by
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hn⟩
  have h1 : n ∣ a * m := Nat.dvd_of_mod_eq_zero h0
  have h2 : n ∣ a := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hm) h1
  exact absurd (Nat.le_of_dvd ha0 h2) (not_le.mpr han)

theorem two_rem_ne {n a m : ℕ} (hn : 0 < n) (ha0 : 0 < a) (han : a < n) (hna : 2 * a ≠ n) (hm : m.Coprime n) :
    2 * ((a * m) % n) ≠ n := by
  intro h
  have hdm : n * ((a * m) / n) + (a * m) % n = a * m := Nat.div_add_mod (a * m) n
  have h1 : n ∣ 2 * a * m := by
    refine ⟨2 * ((a * m) / n) + 1, ?_⟩
    nlinarith
  have h2 : n ∣ 2 * a := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hm) h1
  obtain ⟨c, hc⟩ := h2
  have hc2 : c < 2 := by
    by_contra hh
    push Not at hh
    have : n * 2 ≤ n * c := Nat.mul_le_mul_left n hh
    omega
  interval_cases c <;> omega

theorem conj_form (n n' d c m M m0 : ℕ) (hnd : n = d * n') (hdM : d ∣ M) (hm : m % M = m0) :
    (c * n' * m) % n = n' * ((c * m0) % d) := by
  have h1 : c * n' * m = n' * (c * m) := by ring
  have h2 : n = n' * d := by rw [hnd]; ring
  rw [h1, h2, Nat.mul_mod_mul_left]
  congr 1
  have h3 : m % d = m0 % d := by
    rw [← hm]; exact (Nat.mod_mod_of_dvd m hdM).symm
  rw [Nat.mul_mod, h3, ← Nat.mul_mod]

end Erdos634.Laczkovich.L23S
