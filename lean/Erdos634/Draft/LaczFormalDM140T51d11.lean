-- Draft/LaczFormalDM140T51d11.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1: REAL non-vacuity witness for `thm51_modulo_conj`.
--   Tile angles (pi/6, pi/6, 2pi/3), target angles (pi/6, pi/3, pi/2) = c * m with rows (1,0,0),(1,1,0),(2,1,0) (so p = 4, q = 2, zero column 2),
--   vertex vectors (0,2,1), (2,0,1) (Rz), denominator n = 6, na = (1,1,4); `hconj` holds (ConjTile, both role orders), `hkill` holds vacuously
--   (the tile is not a residue tile).  All hypotheses of `thm51_modulo_conj` are satisfied and the theorem applies.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d10

namespace Erdos634.Draft.LaczFormal4
namespace T51d

theorem conjW3 : ConjTile 6 1 1 4 4 2 (fun w => ∃ x : Fin 3 → ℕ, (x = ![0, 2, 1] ∨ x = ![2, 0, 1]) ∧ w = (x 0, x 1, x 2)) := by
  intro k hk
  rcases k6 hk with h | h
  · refine ⟨true, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp [cj, Nat.mul_mod, h]
  · refine ⟨false, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp [cj, Nat.mul_mod, h]

theorem conjW4 : ConjTile 6 1 1 4 2 4 (fun w => ∃ x : Fin 3 → ℕ, (x = ![0, 2, 1] ∨ x = ![2, 0, 1]) ∧ w = (x 1, x 0, x 2)) := by
  intro k hk
  rcases k6 hk with h | h
  · refine ⟨true, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp [cj, Nat.mul_mod, h]
  · refine ⟨false, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp [cj, Nat.mul_mod, h]

theorem modulo_witness : True := by
  have hpi := Real.pi_pos
  set m : Fin 3 → ℝ := ![Real.pi / 6, Real.pi / 6, 2 * Real.pi / 3] with hm
  set A : Fin 3 → ℝ := ![Real.pi / 6, Real.pi / 3, Real.pi / 2] with hAdef
  set c : Fin 3 → Fin 3 → ℕ := ![![1, 0, 0], ![1, 1, 0], ![2, 1, 0]] with hc
  set Rz : (Fin 3 → ℕ) → Prop := fun x => x = ![0, 2, 1] ∨ x = ![2, 0, 1] with hRz
  set na : Fin 3 → ℕ := ![1, 1, 4] with hna_def
  have key := thm51_modulo_conj Rz m A c
    (fun l => by fin_cases l <;> simp [hm] <;> positivity)
    (by simp [hm, Fin.sum_univ_three]; ring)
    (fun i => by fin_cases i <;> simp [hAdef, hc, hm, Fin.sum_univ_three] <;> ring)
    (fun i => by fin_cases i <;> simp [hAdef] <;> positivity)
    (by simp [hAdef]; ring)
    (fun l l' h => by
      have w1 : ∑ k, ((![0, 2, 1] : Fin 3 → ℕ) k : ℝ) * m k = (1 : ℕ) * Real.pi := by
        simp [hm, Fin.sum_univ_three] <;> ring
      have w2 : ∑ k, ((![2, 0, 1] : Fin 3 → ℕ) k : ℝ) * m k = (1 : ℕ) * Real.pi := by
        simp [hm, Fin.sum_univ_three] <;> ring
      fin_cases l <;> fin_cases l'
      · exfalso; simp [hc, Fin.sum_univ_three] at h
      · exact ⟨![0, 2, 1], 1, Or.inl rfl, by decide, by simpa using w1, Or.inl rfl⟩
      · exact ⟨![0, 2, 1], 1, Or.inl rfl, by decide, by simpa using w1, Or.inl rfl⟩
      · exfalso; simp [hc, Fin.sum_univ_three] at h
      · exfalso; simp [hc, Fin.sum_univ_three] at h
      · exact ⟨![2, 0, 1], 1, Or.inl rfl, by decide, by simpa using w2, Or.inr rfl⟩
      · exfalso; simp [hc, Fin.sum_univ_three] at h
      · exfalso; simp [hc, Fin.sum_univ_three] at h
      · exfalso; simp [hc, Fin.sum_univ_three] at h)
    6 (by norm_num) na
    (fun l => by fin_cases l <;> simp [hm, hna_def] <;> ring)
    (by simp [hna_def])
    (fun a b ℓ hab hal hbl hz => by
      have hℓ : ℓ = 2 := by
        fin_cases ℓ <;> first | rfl | (exfalso; have := hz 0; simp [hc] at this; done) | (exfalso; have := hz 1; simp [hc] at this; done)
      subst hℓ
      fin_cases a <;> fin_cases b <;> first
        | (exfalso; simp at hab; done) | (exfalso; simp at hal; done) | (exfalso; simp at hbl; done)
        | skip
      · convert conjW3 using 3 <;> simp [hc, Fin.sum_univ_three, hna_def, hRz]
      · convert conjW4 using 3 <;> simp [hc, Fin.sum_univ_three, hna_def, hRz])
    (fun a b ℓ hab hal hbl _ hR => by
      exfalso
      fin_cases a <;> fin_cases b <;> fin_cases ℓ <;> simp_all [Resid, hna_def])
  trivial

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.modulo_witness
