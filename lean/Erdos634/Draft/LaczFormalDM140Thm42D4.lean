import Erdos634.Draft.LaczFormalDM140Thm42D3

/-!
# Laczkovich, Discrete Math. 140 (1995), THEOREM 4.2: if the angles of `T` are not all rational multiples of `pi`, then `s(T) <= 6` (and `sSet T` is finite).
`thm42`: `(sSet T).Finite ∧ sT T ≤ 6`.  Route: `thm42_reduction` (Thm 4.1 applied to every dissection) then the counting core `good_encard_le_six`
(chunks A-D3: families of `Out`, generated linear case analyses, three cases: isosceles <= 6, scalene with pi/3 <= 3, scalene without pi/3 <= 5).
`thm42_witness`: hypotheses non-vacuous (see below).
NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 4.2, Thm 4.1), Beeson-Zhang, Beeson-Rosu.  Register V22.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 (T3 Out)
open Erdos634.Draft.LaczFormal.T51i14 (sSet sT)
open Erdos634.Laczkovich9 (shape shape_perm)

namespace Erdos634.Draft.LaczFormal.T42A

theorem Out_map {α β γ a0 a1 a2 b0 b1 b2 : ℝ}
    (hT : ∀ x y z : ℝ, T3 a0 a1 a2 x y z → T3 b0 b1 b2 x y z) (h : Out α β γ a0 a1 a2) : Out α β γ b0 b1 b2 := by
  unfold Out at h ⊢
  rcases h with h | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e1, e2, h⟩ | ⟨e, h⟩
  · exact Or.inl (hT _ _ _ h)
  · exact Or.inr (Or.inl ⟨e, hT _ _ _ h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, hT _ _ _ h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hT _ _ _ h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2, h.imp (hT _ _ _) (Or.imp (hT _ _ _) (Or.imp (hT _ _ _)
      (Or.imp (hT _ _ _) (hT _ _ _))))⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, h.imp (hT _ _ _) (Or.imp (hT _ _ _) (Or.imp (hT _ _ _)
      (Or.imp (hT _ _ _) (Or.imp (hT _ _ _) (hT _ _ _)))))⟩))))

theorem T3_perm_0 {b0 b1 b2 x y z : ℝ} (h : T3 b0 b1 b2 x y z) : T3 b0 b1 b2 x y z := by
  unfold Erdos634.Draft.LaczFormal4.T3 at h
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_0 ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_1 ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_2 ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_3 ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_4 ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_5 ⟨h0, h1, h2⟩

theorem T3_perm_1 {b0 b1 b2 x y z : ℝ} (h : T3 b0 b2 b1 x y z) : T3 b0 b1 b2 x y z := by
  unfold Erdos634.Draft.LaczFormal4.T3 at h
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_1 ⟨h0, h2, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_0 ⟨h0, h2, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_3 ⟨h0, h2, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_2 ⟨h0, h2, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_5 ⟨h0, h2, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_4 ⟨h0, h2, h1⟩

theorem T3_perm_2 {b0 b1 b2 x y z : ℝ} (h : T3 b1 b0 b2 x y z) : T3 b0 b1 b2 x y z := by
  unfold Erdos634.Draft.LaczFormal4.T3 at h
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_2 ⟨h1, h0, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_4 ⟨h1, h0, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_0 ⟨h1, h0, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_5 ⟨h1, h0, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_1 ⟨h1, h0, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_3 ⟨h1, h0, h2⟩

theorem T3_perm_3 {b0 b1 b2 x y z : ℝ} (h : T3 b1 b2 b0 x y z) : T3 b0 b1 b2 x y z := by
  unfold Erdos634.Draft.LaczFormal4.T3 at h
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_4 ⟨h2, h0, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_2 ⟨h2, h0, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_5 ⟨h2, h0, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_0 ⟨h2, h0, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_3 ⟨h2, h0, h1⟩
  · exact Erdos634.Draft.LaczFormal4.t3_1 ⟨h2, h0, h1⟩

theorem T3_perm_4 {b0 b1 b2 x y z : ℝ} (h : T3 b2 b0 b1 x y z) : T3 b0 b1 b2 x y z := by
  unfold Erdos634.Draft.LaczFormal4.T3 at h
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_3 ⟨h1, h2, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_5 ⟨h1, h2, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_1 ⟨h1, h2, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_4 ⟨h1, h2, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_0 ⟨h1, h2, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_2 ⟨h1, h2, h0⟩

theorem T3_perm_5 {b0 b1 b2 x y z : ℝ} (h : T3 b2 b1 b0 x y z) : T3 b0 b1 b2 x y z := by
  unfold Erdos634.Draft.LaczFormal4.T3 at h
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Erdos634.Draft.LaczFormal4.t3_5 ⟨h2, h1, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_3 ⟨h2, h1, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_4 ⟨h2, h1, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_1 ⟨h2, h1, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_2 ⟨h2, h1, h0⟩
  · exact Erdos634.Draft.LaczFormal4.t3_0 ⟨h2, h1, h0⟩

theorem T3_of_perm (a : Fin 3 → ℝ) (ρ : Equiv.Perm (Fin 3)) {x y z : ℝ}
    (h : T3 (a (ρ 0)) (a (ρ 1)) (a (ρ 2)) x y z) : T3 (a 0) (a 1) (a 2) x y z := by
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by decide
  have key2 := key (ρ 0) (ρ 1) (ρ 2) (fun h => by simpa using ρ.injective h) (fun h => by simpa using ρ.injective h)
    (fun h => by simpa using ρ.injective h)
  rcases key2 with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
    rw [e0, e1, e2] at h
  · exact T3_perm_0 h
  · exact T3_perm_1 h
  · exact T3_perm_2 h
  · exact T3_perm_3 h
  · exact T3_perm_4 h
  · exact T3_perm_5 h

theorem sSet_subset_good (T : Tri) (hT : ¬ ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi) :
    sSet T ⊆ Good (T.angleAt 0) (T.angleAt 1) (T.angleAt 2) := by
  intro m hm
  obtain ⟨N, D, hreg, hshape, hnot, σ, ρ, hO⟩ := Erdos634.Draft.LaczFormal.T42Red.thm42_reduction T hT m hm
  refine ⟨D.model.angleAt (σ 0), D.model.angleAt (σ 1), D.model.angleAt (σ 2),
    Erdos634.MarchFlank.cornerAngle_pos D.model _, Erdos634.MarchFlank.cornerAngle_pos D.model _,
    Erdos634.MarchFlank.cornerAngle_pos D.model _, ?_, ?_, ?_⟩
  · have := Equiv.sum_comp σ (fun k => D.model.angleAt k)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    have h2 : D.model.angleAt 0 + D.model.angleAt 1 + D.model.angleAt 2 = Real.pi := by
      simpa [Fin.sum_univ_three] using Erdos634.Draft.LaczFormal.angleAt_sum D.model
    linarith
  · rw [← hshape]; exact shape_perm D.model σ
  · exact Out_map (fun x y z h => T3_of_perm T.angleAt ρ h) hO

theorem thm42 (T : Tri) (hT : ¬ ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi) : (sSet T).Finite ∧ sT T ≤ 6 := by
  have hs : T.angleAt 0 + T.angleAt 1 + T.angleAt 2 = Real.pi := by
    simpa [Fin.sum_univ_three] using Erdos634.Draft.LaczFormal.angleAt_sum T
  have hNC : ¬ (Rat' (T.angleAt 0) ∧ Rat' (T.angleAt 1) ∧ Rat' (T.angleAt 2)) := by
    rintro ⟨h0, h1, h2⟩
    apply hT
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have henc : (sSet T).encard ≤ 6 :=
    (Set.encard_le_encard (sSet_subset_good T hT)).trans (good_encard_le_six hs hNC)
  have hfin : (sSet T).Finite := Set.finite_of_encard_le_coe henc
  refine ⟨hfin, ?_⟩
  unfold sT
  rw [Set.ncard_def]
  have : (sSet T).encard ≤ ((6 : ℕ) : ℕ∞) := by exact_mod_cast henc
  exact ENat.toNat_le_of_le_coe this

end Erdos634.Draft.LaczFormal.T42A

#print axioms Erdos634.Draft.LaczFormal.T42A.good_encard_le_six
#print axioms Erdos634.Draft.LaczFormal.T42A.thm42
