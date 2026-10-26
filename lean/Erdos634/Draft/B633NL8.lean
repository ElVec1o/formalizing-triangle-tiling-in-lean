import Mathlib
import Erdos634.Draft.B633NL7
import Erdos634.Draft.B633NK
import Erdos634.Draft.G3CAng

/-!
# B633NL8: the exceptional two-tile case of Theorem 32 (1) realised by two REAL dissections of the same triangle (audit gap G2)

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Thm 32 (1), Example 6.1), Laczkovich (DM 140 Thms 2.4, 2.5 through `LaczL35`), Beeson-Rosu, Bonfioli, Paliy, Herdt.
Example 6.1: `T = (2 alpha, 2 beta, pi/3)`, `cos alpha = 13/14`.  `B633NL7.ex61_exist1` provides TWO real non-reptile dissections of `T`: `D` with tile `(alpha, beta, 2 pi/3)` and `D'` with tile `(2 alpha, pi/3 - 2 alpha, 2 pi/3)`.
`B633NK.thm32_unique` applied to the pair has the alternatives "same tile angles" or `Exc`; the tiles differ (`alpha` irrational), so the outcome is `Exc`: the exceptional case (1) of the printed theorem is a theorem about a real pair.
The count of the second tiling (126720 in the paper) is not constructed here: only its EXISTENCE (Laczkovich's construction); the number stays an area identity (`B633NL5.ex61_counts`).
For the 28-target (`thm32_three_tile_applied`): the conclusion is the trivial `Perm model model` because only one dissection (`D = D'`) of that target is in the corpus; recorded as a hypothesis witness only.
-/

open Real Erdos634.Geometry Erdos634.Draft.B633NL5 Erdos634.Draft.B633NL7

namespace Erdos634.Draft.B633NL8

theorem α61_irr : ¬ ∃ r : ℚ, α61 = (r : ℝ) * π :=
  Erdos634.Draft.G3CAng.irrPi_of_cos α61 (13 / 14) (by rw [cos_α61]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem nodup61 : [A61, B61, π / 3].Nodup := by
  have hirr := α61_irr
  have hpi := pi_pos
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h; unfold A61 B61 at h; exact hirr ⟨1 / 6, by push_cast; linarith⟩
  · intro h; unfold A61 at h; exact hirr ⟨1 / 6, by push_cast; linarith⟩
  · intro h; unfold B61 at h; exact hirr ⟨1 / 6, by push_cast; linarith⟩

theorem ex61_exc : ∃ (T : Erdos634.Geometry.Tri) (n n' : ℕ) (D : CongruentDissection n) (D' : CongruentDissection n'),
    D.target = T ∧ D'.target = T ∧
    [A61 / 2, B61 / 2, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
    [A61, π / 3 - A61, 2 * π / 3].Perm [D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2] ∧
    Erdos634.Draft.B633NK.Exc [T.angleAt 0, T.angleAt 1, T.angleAt 2]
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] [D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2] := by
  obtain ⟨T, hT, ⟨n, D, hDt, -, hmod, hnr⟩, ⟨n', D', hDt', -, hmod', hnr'⟩⟩ := ex61_exist1
  have hniso : ∀ i j : Fin 3, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j := by
    have hnd : [T.angleAt 0, T.angleAt 1, T.angleAt 2].Nodup := (hT.nodup_iff).mp nodup61
    rw [hDt]
    intro i j hij h
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at hnd
    have h0 := hnd.1.1
    have h1 := hnd.1.2
    have h2 := hnd.2
    fin_cases i <;> fin_cases j <;> simp at hij h <;> first | exact h0 h | exact h1 h | exact h2 h | exact h0 h.symm | exact h1 h.symm | exact h2 h.symm
  have hLL' : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D'.target.angleAt 0, D'.target.angleAt 1, D'.target.angleAt 2] := by rw [hDt, hDt']
  rcases Erdos634.Draft.B633NK.thm32_unique D D' hniso hLL' hnr hnr' with hperm | hexc
  · exfalso
    have h := (hmod.trans hperm).trans hmod'.symm
    have hirr := α61_irr
    have hpi := pi_pos
    have hα := α61_pos
    have hl := α61_lt
    have hm : A61 / 2 ∈ [A61, π / 3 - A61, 2 * π / 3] := h.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    unfold A61 at hm
    rcases hm with h1 | h1 | h1
    · linarith
    · exact hirr ⟨1 / 9, by push_cast; linarith⟩
    · linarith
  · refine ⟨T, n, n', D, D', hDt, hDt', hmod, hmod', ?_⟩
    rw [hDt] at hexc
    exact hexc

end Erdos634.Draft.B633NL8

#print axioms Erdos634.Draft.B633NL8.ex61_exc
