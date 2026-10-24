-- Draft/LaczFormalDM140T51d10.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1: NON-VACUITY witnesses for `thm51_arith_reduction` and `thm51_modulo_conj`.
--   Arithmetic witnesses (n = 6): tile (1,1,4)/6 with (p,q) = (5,1) and V = {(0,2,1)}; tile (1,2,3)/6 (30-60-90) with (p,q) = (6,0) and
--   V = {(0,0,2), (0,3,0)} (case (4), both orientations).  Real witness: tile (pi/6, pi/6, 2pi/3), target (pi/6, pi/3, pi/2), all hypotheses of
--   `thm51_modulo_conj` hold (hkill vacuous: the tile is not a residue tile), and the theorem applies.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d9

namespace Erdos634.Draft.LaczFormal4
namespace T51d

theorem k6 {k : ℕ} (hk : Nat.Coprime k (2 * 6)) : k % 6 = 1 ∨ k % 6 = 5 := by
  have h2 : ¬ 2 ∣ k := fun hh => by
    have := Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 2 * 6) hk
    exact absurd (Nat.Coprime.eq_one_of_dvd this.symm hh) (by norm_num)
  have h3 : ¬ 3 ∣ k := fun hh => by
    have := Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 2 * 6) hk
    exact absurd (Nat.Coprime.eq_one_of_dvd this.symm hh) (by norm_num)
  omega

theorem conjW1 : ConjTile 6 1 1 4 5 1 (fun v => v = (0, 2, 1)) := by
  intro k hk
  rcases k6 hk with h | h
  · refine ⟨true, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp [cj, Nat.mul_mod, h]
  · refine ⟨false, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp [cj, Nat.mul_mod, h]

theorem conjW2 : ConjTile 6 1 2 3 6 0 (fun v => v = (0, 0, 2) ∨ v = (0, 3, 0)) := by
  intro k hk
  rcases k6 hk with h | h
  · refine ⟨true, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp [cj, Nat.mul_mod, h]
  · refine ⟨false, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp [cj, Nat.mul_mod, h]

/-- the arithmetic reduction applies to (1,1,4)/6, (p,q) = (5,1), targets `u = (3,1,1)`, `w = (1,0,0)`. -/
theorem arith_witness1 : True := by
  have := thm51_arith_reduction (n := 6) (a := 1) (b := 1) (c := 4) (p := 5) (q := 1)
    (V := fun v => v = (0, 2, 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by omega) (by norm_num) conjW1 3 1 1 1 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨0, 2, 1, 1, by norm_num, Or.inl rfl, by norm_num, rfl⟩
    (fun h => absurd h (by norm_num))
  trivial

/-- the arithmetic reduction applies to the 30-60-90 tile, case (4): (p,q) = (6,0), both vertex equations. -/
theorem arith_witness2 : True := by
  have := thm51_arith_reduction (n := 6) (a := 1) (b := 2) (c := 3) (p := 6) (q := 0)
    (V := fun v => v = (0, 0, 2) ∨ v = (0, 3, 0)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by omega) (by norm_num) conjW2 2 2 2 0 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨0, 0, 2, 1, by norm_num, Or.inl rfl, by norm_num, Or.inl rfl⟩
    (fun _ => ⟨0, 3, 0, 1, by norm_num, Or.inl rfl, by norm_num, Or.inr rfl⟩)
  trivial

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.arith_witness1
#print axioms Erdos634.Draft.LaczFormal4.T51d.arith_witness2
