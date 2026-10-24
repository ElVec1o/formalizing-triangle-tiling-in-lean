import Mathlib
import Erdos634.Draft.LaczFormal4e
import Erdos634.Draft.BeesonOther633C
import Erdos634.TilePlacement

/-!
# Beeson-Laczkovich-Zhang, "Solution of Erdos Problem 633" (arXiv 2604.03609 v3): Theorem 11 derived from Laczkovich Thm 4.1 (`thm41_sim`)

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (2604.03609), Laczkovich (Discrete Math. 140 (1995), Thm 4.1, formalized as
`LaczFormal4.thm41_sim`), Beeson-Rosu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

`thm11`: for a dissection `D` of a NON-ISOSCELES triangle `T` into triangles with the angles of `D.model` (sizes arbitrary, so also the
congruent case), either the tiling is a reptiling (`T` has the angles of the tile), or there are tile angles `alpha, beta` with `alpha`
not a rational multiple of `pi`, `Inc alpha beta`, and the angle list of `T` satisfies `Thm11Shapes alpha beta` (Group 1 or Group 2).
Hypothesis `hrat` is the printed Thm 5 (Laczkovich Thm 5.3, commensurable angles: reptiling), NOT proved here: it is used only when all tile
angles are rational multiples of `pi`; in the other case `thm41_sim` is used and the printed proof (drop isosceles cases) is carried out.
`thm11_inc_free` is the corollary feeding `BeesonOther633C.prop15_angles` etc. (their `Thm11Shapes` and `Inc` hypotheses are now supplied).
-/

open scoped Classical
open Real Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.Draft.G3CAng Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal4 Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C

namespace Erdos634.Draft.BeesonOther633F

lemma t3_perm {a0 a1 a2 x y z : ℝ} (h : T3 a0 a1 a2 x y z) : [a0, a1, a2].Perm [x, y, z] := by
  have r4 : [y, z, x].Perm [x, y, z] :=
    (List.Perm.cons y (List.Perm.swap x z [])).trans (List.Perm.swap x y [z])
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2]
  all_goals first
    | exact List.Perm.refl _
    | exact List.Perm.cons _ (List.Perm.swap y z [])
    | exact List.Perm.swap x y [z]
    | exact r4
    | exact (List.Perm.swap x z [y]).trans (List.Perm.cons x (List.Perm.swap y z []))
    | exact (List.Perm.swap y z [x]).trans r4

lemma perm_ofPerm (f : Fin 3 → ℝ) (ρ : Equiv.Perm (Fin 3)) :
    [f (ρ 0), f (ρ 1), f (ρ 2)].Perm [f 0, f 1, f 2] := by
  have : ∀ ρ : Equiv.Perm (Fin 3), [ρ 0, ρ 1, ρ 2].Perm [0, 1, 2] := by decide
  simpa using (this ρ).map f

lemma inc_of_lin {α β r s : ℝ} (hα : ¬ ∃ q : ℚ, α = q * π) (hβ : β = r * α + s * π) (hr : ∃ r' : ℚ, r = r')
    (hs : ∃ s' : ℚ, s = s' ∧ s' ≠ 0) : Inc α β := by
  obtain ⟨r', rfl⟩ := hr
  obtain ⟨s', rfl, hs0⟩ := hs
  intro p q hpq
  rw [hβ] at hpq
  by_cases hc : p + q * r' = 0
  · have hq : (q : ℝ) * s' * π = 0 := by
      have : (p + q * r' : ℝ) = 0 := by exact_mod_cast hc
      linear_combination hpq - α * this
    have hq0 : q = 0 := by
      have h1 : (q : ℝ) * s' = 0 := by
        rcases mul_eq_zero.mp hq with h | h
        · exact h
        · exact absurd h Real.pi_ne_zero
      have : (q * s' : ℚ) = 0 := by exact_mod_cast h1
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hs0
    subst hq0
    refine ⟨?_, rfl⟩
    simpa using hc
  · exfalso
    apply hα
    refine ⟨-(q * s') / (p + q * r'), ?_⟩
    have hc' : ((p + q * r' : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hc
    push_cast at hc' ⊢
    field_simp
    linarith



lemma t3_noniso {a0 a1 a2 x y z : ℝ} (h : T3 a0 a1 a2 x y z) (hxy : x = y ∨ y = z ∨ x = z)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) : False := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
  rcases hxy with e | e | e <;>
  first | exact h01 (by linarith) | exact h02 (by linarith) | exact h12 (by linarith)

lemma irr_of_lin {α β γ : ℝ} (hall : ¬ ∃ qa qb qc : ℚ, α = qa * π ∧ β = qb * π ∧ γ = qc * π)
    (hsum : α + β + γ = π) (r s : ℚ) (hβ : β = r * α + s * π) : ¬ ∃ q : ℚ, α = q * π := by
  rintro ⟨q, hq⟩
  apply hall
  refine ⟨q, r * q + s, 1 - (q + (r * q + s)), hq, ?_, ?_⟩
  · push_cast; rw [hβ, hq]; ring
  · push_cast
    have : γ = π - α - β := by linarith
    rw [this, hβ, hq]; ring

/-- Core of Thm 11: the printed conclusion `Out` of Thm 4.1 for a non-isosceles target, given that not all tile angles are rational multiples of pi. -/
theorem core {α β γ a0 a1 a2 : ℝ} (hsum : α + β + γ = π)
    (hall : ¬ ∃ qa qb qc : ℚ, α = qa * π ∧ β = qb * π ∧ γ = qc * π)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (h : Out α β γ a0 a1 a2) :
    [a0, a1, a2].Perm [α, β, γ] ∨ ∃ α' β' : ℝ, (¬ ∃ q : ℚ, α' = q * π) ∧ Inc α' β' ∧
      Thm11Shapes α' β' [a0, a1, a2] ∧ [α', β', π - α' - β'].Perm [α, β, γ] := by
  have hg : π - α - β = γ := by linarith
  have ni := fun {x y z : ℝ} (t : T3 a0 a1 a2 x y z) (e : x = y ∨ y = z ∨ x = z) => t3_noniso t e h01 h02 h12
  rcases h with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hb, hgm, h⟩ | ⟨hgm, h⟩
  · exact Or.inl (t3_perm h)
  · exact (ni h (Or.inl rfl)).elim
  · exact (ni h (Or.inl rfl)).elim
  · exact (ni h (Or.inl rfl)).elim
  · have hrel : 3 * α + 2 * β = π := by linarith
    have hirr := irr_of_lin hall hsum (-3 / 2) (1 / 2) (by push_cast; linarith)
    have hinc : Inc α β := inc_of_lin hirr (r := -3 / 2) (s := 1 / 2) (by linarith) ⟨-3 / 2, by norm_num⟩
      ⟨1 / 2, by norm_num, by norm_num⟩
    have hp : [α, β, π - α - β].Perm [α, β, γ] := by rw [hg]
    rcases h with h | h | h | h | h
    · exact (ni h (Or.inl rfl)).elim
    · exact (ni h (Or.inl rfl)).elim
    · exact Or.inr ⟨α, β, hirr, hinc, Or.inl ⟨hrel, Or.inl (t3_perm h)⟩, hp⟩
    · exact (ni h (Or.inr (Or.inl rfl))).elim
    · exact Or.inr ⟨α, β, hirr, hinc, Or.inl ⟨hrel, Or.inr ((t3_perm h).trans (List.Perm.swap (2 * α) β [α + β]))⟩, hp⟩
  · have hrel : 3 * α + 3 * β = π := by linarith
    have hirr := irr_of_lin hall hsum (-1) (1 / 3) (by push_cast; linarith)
    have hinc : Inc α β := inc_of_lin hirr (r := -1) (s := 1 / 3) (by linarith) ⟨-1, by norm_num⟩
      ⟨1 / 3, by norm_num, by norm_num⟩
    have hp : [α, β, π - α - β].Perm [α, β, γ] := by rw [hg]
    rcases h with h | h | h | h | h | h
    · exact (ni h (Or.inl rfl)).elim
    · have h' : T3 a0 a1 a2 α (2 * α) (3 * β) := by rw [show 3 * β = π - 3 * α by linarith]; exact h
      exact Or.inr ⟨α, β, hirr, hinc, Or.inr ⟨hrel, Or.inl (t3_perm h')⟩, hp⟩
    · exact Or.inr ⟨α, β, hirr, hinc, Or.inr ⟨hrel, Or.inr (Or.inl (t3_perm h))⟩, hp⟩
    · exact Or.inr ⟨α, β, hirr, hinc, Or.inr ⟨hrel, Or.inr (Or.inr (Or.inl (t3_perm h)))⟩, hp⟩
    · exact Or.inr ⟨α, β, hirr, hinc, Or.inr ⟨hrel, Or.inr (Or.inr (Or.inr (t3_perm h)))⟩, hp⟩
    · exact (ni h (Or.inl rfl)).elim

lemma shapes_perm {α β : ℝ} {L L' : List ℝ} (hp : L'.Perm L) (h : Thm11Shapes α β L) : Thm11Shapes α β L' := by
  unfold Thm11Shapes at *
  rcases h with ⟨e, h⟩ | ⟨e, h⟩
  · exact Or.inl ⟨e, h.imp hp.trans hp.trans⟩
  · exact Or.inr ⟨e, h.imp hp.trans (Or.imp hp.trans (Or.imp hp.trans hp.trans))⟩

/-- **Theorem 11** (Beeson-Laczkovich-Zhang; corollary of Laczkovich 1995 Thm 4.1).  See the header; `hrat` is the printed Thm 5. -/
theorem thm11 {N : ℕ} (D : Erdos634.Draft.LaczFormal.RG.SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hniso : ∀ i j, i ≠ j → T.angleAt i ≠ T.angleAt j)
    (hrat : (∀ l, ∃ q : ℚ, D.model.angleAt l = q * π) →
      [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) :
    [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∨
    ∃ α β : ℝ, (¬ ∃ q : ℚ, α = q * π) ∧ Inc α β ∧
      Thm11Shapes α β [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧
      [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  by_cases hall : ∀ l, ∃ q : ℚ, D.model.angleAt l = q * π
  · exact Or.inl (hrat hall)
  obtain ⟨σ, ρ, hout⟩ := thm41_sim D T hreg hall
  have hsum : D.model.angleAt (σ 0) + D.model.angleAt (σ 1) + D.model.angleAt (σ 2) = π := by
    have := Equiv.sum_comp σ (fun k => D.model.angleAt k)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [Erdos634.Draft.LaczFormal.angleAt_sum D.model]
  have hall' : ¬ ∃ qa qb qc : ℚ, D.model.angleAt (σ 0) = qa * π ∧ D.model.angleAt (σ 1) = qb * π ∧
      D.model.angleAt (σ 2) = qc * π := by
    rintro ⟨qa, qb, qc, ha, hb, hc⟩
    apply hall
    intro l
    obtain ⟨i, rfl⟩ := σ.surjective l
    fin_cases i
    · exact ⟨qa, ha⟩
    · exact ⟨qb, hb⟩
    · exact ⟨qc, hc⟩
  have n01 := hniso (ρ 0) (ρ 1) (fun h => by simpa using ρ.injective h)
  have n02 := hniso (ρ 0) (ρ 2) (fun h => by simpa using ρ.injective h)
  have n12 := hniso (ρ 1) (ρ 2) (fun h => by simpa using ρ.injective h)
  have pT := perm_ofPerm (fun k => T.angleAt k) ρ
  have pM := perm_ofPerm (fun k => D.model.angleAt k) σ
  rcases core hsum hall' n01 n02 n12 hout with h | ⟨α, β, h1, h2, h3, h4⟩
  · exact Or.inl ((pT.symm.trans h).trans pM)
  · exact Or.inr ⟨α, β, h1, h2, shapes_perm pT.symm h3, h4.trans pM⟩



/-- **Non-vacuity of `thm11`** on the kernel-checked 143-tiling (tile (3,5,7), target (39,49,55), scalene, `alpha` irrational): the hypotheses
`hniso` holds and `hall` fails (so `hrat` is vacuous there), and the dissection is a `SimRD`. -/
theorem thm11_witness : ∃ (D : Erdos634.Draft.LaczFormal.RG.SimRD 143) (T : Tri), D.region = T.carrier ∧
    (∀ i j, i ≠ j → T.angleAt i ≠ T.angleAt j) ∧ ¬ ∀ l, ∃ q : ℚ, D.model.angleAt l = q * π := by
  obtain ⟨D, t01, t12, t20, m01, m12, m20⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  have M2 : D.model.oppLen 2 = 14 * 3 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 3 : ℝ) ^ 2 = 1764 by norm_num]; exact m01)
  have M0 : D.model.oppLen 0 = 14 * 5 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 5 : ℝ) ^ 2 = 4900 by norm_num]; exact m12)
  have M1 : D.model.oppLen 1 = 14 * 7 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 7 : ℝ) ^ 2 = 9604 by norm_num]; exact m20)
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2 with hσ
  have σ0 : σ 0 = 2 := by decide
  have σ1 : σ 1 = 0 := by decide
  have σ2 : σ 2 = 1 := by decide
  have o0 : D.model.oppLen (σ 0) = 14 * 3 := by rw [σ0]; exact M2
  have o1 : D.model.oppLen (σ 1) = 14 * 5 := by rw [σ1]; exact M0
  have o2 : D.model.oppLen (σ 2) = 14 * 7 := by rw [σ2]; exact M1
  have cosα : Real.cos (D.model.angleAt (σ 0)) = 13 / 14 := by
    rw [cos_s0 D.model σ (by rw [o1]; norm_num) (by rw [o2]; norm_num), o0, o1, o2]; norm_num
  have α_irr : IrrPi (D.model.angleAt (σ 0)) :=
    irrPi_of_cos _ (13 / 14) (by rw [cosα]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnot : ¬ ∀ l, ∃ q : ℚ, D.toRegion.model.angleAt l = q * Real.pi := fun h => α_irr (h (σ 0))
  have S0 : dist (D.target.pts 0) (D.target.pts 1) = 14 * 39 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 39 : ℝ) ^ 2 = 298116 by norm_num]; exact t01)
  have S1 : dist (D.target.pts 1) (D.target.pts 2) = 14 * 49 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 49 : ℝ) ^ 2 = 470596 by norm_num]; exact t12)
  have S2 : dist (D.target.pts 2) (D.target.pts 0) = 14 * 55 :=
    Erdos634.Draft.LaczFormal.BZL7Wit.dist_of_sq (by norm_num) dist_nonneg (by rw [show (14 * 55 : ℝ) ^ 2 = 592900 by norm_num]; exact t20)
  have a01 : D.target.angleAt 0 < D.target.angleAt 1 :=
    Erdos634.TilePlacement.angleAt_lt D.target 0 (by
      show dist (D.target.pts 1) (D.target.pts 2) < dist (D.target.pts 2) (D.target.pts 0)
      rw [S1, S2]; norm_num)
  have a20 : D.target.angleAt 2 < D.target.angleAt 0 :=
    Erdos634.TilePlacement.angleAt_lt D.target 2 (by
      show dist (D.target.pts 0) (D.target.pts 1) < dist (D.target.pts 1) (D.target.pts 2)
      rw [S0, S1]; norm_num)
  refine ⟨toSimRD D.toRegion, D.target, rfl, ?_, hnot⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h; simp at h; linarith)

#print axioms Erdos634.Draft.BeesonOther633F.thm11
#print axioms Erdos634.Draft.BeesonOther633F.thm11_witness

end Erdos634.Draft.BeesonOther633F
