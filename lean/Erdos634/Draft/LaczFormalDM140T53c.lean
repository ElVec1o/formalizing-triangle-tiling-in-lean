import Erdos634.Draft.LaczFormal9k

/-!
# Laczkovich, Discrete Math. 140 (1995), Theorem 5.3: the cardinality `c(T)`

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

Printed (p. 93): `c(T)` = number of non-similar triangles `Delta` such that `T` is dissected into congruent triangles similar to
`Delta`.  Thm 5.3: if the angles of `T` are rational multiples of `pi` and `T` is not equilateral then `c(T) <= 2`; `c(T) = 1` if `T`
is not isosceles or is the isosceles right triangle, `c(T) = 2` if `T` is isosceles, neither right nor equilateral.
Here a similarity class is its angle multiset (`shape`, AAA), `cSet T` is the set of shapes of tiles of `CongruentDissection`s of `T`
(any `N`), and `cT T = (cSet T).ncard`.  `s(T) <= 4` is NOT treated in THIS file (it is `T51i14.thm53_sT_le_four`; assembled with c(T) in `T51i15.thm53_full`; stale text corrected 2026-10-24, comment-only).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

namespace Erdos634.Laczkovich9

/-- similarity class of a triangle: its multiset of angles. -/
noncomputable def shape (S : Tri) : Multiset ℝ := {S.angleAt 0, S.angleAt 1, S.angleAt 2}

/-- the similarity classes of congruent tiles of `T`. -/
def cSet (T : Tri) : Set (Multiset ℝ) :=
  {m | ∃ (N : ℕ) (D : CongruentDissection N), D.target = T ∧ shape D.model = m}

/-- `c(T)`. -/
noncomputable def cT (T : Tri) : ℕ := (cSet T).ncard

theorem multiset_fin3 (g : Fin 3 → ℝ) : Multiset.map g Finset.univ.val = {g 0, g 1, g 2} := by
  rw [Fin.univ_val_map]; rfl

theorem shape_perm (S : Tri) (σ : Equiv.Perm (Fin 3)) :
    shape S = {S.angleAt (σ 0), S.angleAt (σ 1), S.angleAt (σ 2)} := by
  have h1 := multiset_fin3 S.angleAt
  have h2 : Multiset.map S.angleAt Finset.univ.val = Multiset.map (S.angleAt ∘ σ) Finset.univ.val := by
    rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    simp
  rw [shape, ← h1, h2, multiset_fin3]; rfl

theorem shape_of_tileAngles {N : ℕ} (D : CongruentDissection N) {x y z : ℝ} (h : TileAngles D x y z) :
    shape D.model = {x, y, z} := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  rw [shape_perm D.model σ, h0, h1, h2]

theorem shape_of_perm_eq {S T : Tri} (σ : Equiv.Perm (Fin 3)) (h : ∀ k, S.angleAt (σ k) = T.angleAt k) :
    shape S = shape T := by
  rw [shape_perm S σ, h, h, h]; rfl

theorem self_mem_cSet (T : Tri) : shape T ∈ cSet T := ⟨1, selfDissection T, rfl, rfl⟩

theorem angle_sum3 (T : Tri) : T.angleAt 0 + T.angleAt 1 + T.angleAt 2 = Real.pi := by
  exact T.angleAt_sum

theorem eq_of_two_pairs (a : Fin 3 → ℝ) (hne : ¬ (a 0 = a 1 ∧ a 1 = a 2)) (i j k l : Fin 3)
    (hij : i ≠ j) (hi : a i = a j) (hkl : k ≠ l) (hk : a k = a l) : a i = a k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp at hij hkl hi hk ⊢ <;>
    first | rfl | (exfalso; apply hne; constructor <;> linarith) | linarith

theorem not_all_eq (T : Tri) (hne : ∃ k, T.angleAt k ≠ Real.pi / 3) :
    ¬ (T.angleAt 0 = T.angleAt 1 ∧ T.angleAt 1 = T.angleAt 2) := by
  rintro ⟨h1, h2⟩
  have hs := angle_sum3 T
  obtain ⟨k, hk⟩ := hne
  apply hk
  fin_cases k <;> simp <;> linarith

theorem nonEq_of_target {N : ℕ} (D : CongruentDissection N) (hne : ¬ Equilateral D) :
    ∃ k, D.target.angleAt k ≠ Real.pi / 3 := by
  by_contra h; push_neg at h; exact hne h

/-- **Thm 5.3, `c(T) <= 2`** (non-equilateral, commensurable angles): `cSet T` is finite with at most two classes. -/
theorem thm53_cT_le_two (T : Tri) (hne : ∃ k, T.angleAt k ≠ Real.pi / 3) (hcomm : CommAngles T) :
    (cSet T).Finite ∧ cT T ≤ 2 := by
  have hne' := not_all_eq T hne
  have key : ∀ (N : ℕ) (D : CongruentDissection N), D.target = T → ¬ Equilateral D := by
    intro N D hD hE
    apply hne'
    have := fun k => hE k
    rw [hD] at this
    exact ⟨(this 0).trans (this 1).symm, (this 1).trans (this 2).symm⟩
  by_cases hp : ∃ (α : ℝ) (j₁ j₂ : Fin 3), j₁ ≠ j₂ ∧ T.angleAt j₁ = α ∧ T.angleAt j₂ = α
  · obtain ⟨α, j₁, j₂, hj, h1, h2⟩ := hp
    have hsub : cSet T ⊆ {shape T, ({α, Real.pi / 2 - α, Real.pi / 2} : Multiset ℝ)} := by
      rintro m ⟨N, D, hD, rfl⟩
      subst hD
      rcases thm53_c_classify D (key N D rfl) hcomm with ⟨σ, hσ⟩ | ⟨β, i₁, i₂, hi, g1, g2, ht⟩
      · left; exact shape_of_perm_eq σ hσ
      · right
        have hβ : β = α := by
          have := eq_of_two_pairs D.target.angleAt hne' i₁ i₂ j₁ j₂ hi (g1.trans g2.symm) hj (h1.trans h2.symm)
          rw [← g1, this, h1]
        subst hβ
        exact shape_of_tileAngles D ht
    have hfin : (cSet T).Finite := (Set.toFinite _).subset hsub
    refine ⟨hfin, ?_⟩
    calc cT T ≤ ({shape T, ({α, Real.pi / 2 - α, Real.pi / 2} : Multiset ℝ)} : Set (Multiset ℝ)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
          refine (Set.ncard_insert_le _ _).trans ?_
          rw [Set.ncard_singleton]
  · 
    have hsub : cSet T ⊆ {shape T} := by
      rintro m ⟨N, D, hD, rfl⟩
      subst hD
      rcases thm53_c_classify D (key N D rfl) hcomm with ⟨σ, hσ⟩ | ⟨β, i₁, i₂, hi, g1, g2, -⟩
      · exact shape_of_perm_eq σ hσ
      · exact absurd ⟨β, i₁, i₂, hi, g1, g2⟩ hp
    refine ⟨(Set.toFinite _).subset hsub, ?_⟩
    calc cT T ≤ ({shape T} : Set (Multiset ℝ)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
      _ ≤ 2 := by norm_num

/-- **Thm 5.3, `c(T) = 1` when `T` is not isosceles** (three distinct angles). -/
theorem thm53_cT_scalene (T : Tri) (hcomm : CommAngles T)
    (hs : ∀ i j : Fin 3, i ≠ j → T.angleAt i ≠ T.angleAt j) : cSet T = {shape T} ∧ cT T = 1 := by
  have hne : ¬ Equilateral (selfDissection T) := by
    intro hE
    exact hs 0 1 (by decide) ((hE 0).trans (hE 1).symm)
  have hset : cSet T = {shape T} := by
    apply Set.Subset.antisymm
    · rintro m ⟨N, D, hD, rfl⟩
      subst hD
      have hne2 : ¬ Equilateral D := fun hE => hs 0 1 (by decide) ((hE 0).trans (hE 1).symm)
      obtain ⟨σ, hσ⟩ := thm53_c_scalene D hne2 hcomm hs
      exact shape_of_perm_eq σ hσ
    · intro m hm; rw [Set.mem_singleton_iff] at hm; subst hm; exact self_mem_cSet T
  exact ⟨hset, by rw [cT, hset, Set.ncard_singleton]⟩

/-- **Thm 5.3, `c(T) = 1` for the isosceles right triangle** (angles `pi/4, pi/4, pi/2` in some order). -/
theorem thm53_cT_right_isosceles (T : Tri) (hcomm : CommAngles T)
    (hT : ∃ τ : Equiv.Perm (Fin 3), T.angleAt (τ 0) = Real.pi / 4 ∧ T.angleAt (τ 1) = Real.pi / 4 ∧
      T.angleAt (τ 2) = Real.pi / 2) : cSet T = {shape T} ∧ cT T = 1 := by
  have hpi := Real.pi_pos
  have hsT : shape T = {Real.pi / 4, Real.pi / 4, Real.pi / 2} := by
    obtain ⟨τ, g0, g1, g2⟩ := hT
    rw [shape_perm T τ, g0, g1, g2]
  have hset : cSet T = {shape T} := by
    apply Set.Subset.antisymm
    · rintro m ⟨N, D, hD, rfl⟩
      subst hD
      have := thm53_c_right_isosceles D hcomm hT
      rw [shape_of_tileAngles D this, hsT]
      rfl
    · intro m hm; rw [Set.mem_singleton_iff] at hm; subst hm; exact self_mem_cSet T
  exact ⟨hset, by rw [cT, hset, Set.ncard_singleton]⟩

/-- **Thm 5.3, `c(T) = 2` for an isosceles `T` (apex at vertex 2) that is neither right nor equilateral.** -/
theorem thm53_cT_isosceles (T : Tri) (hiso : dist (T.pts 2) (T.pts 0) = dist (T.pts 2) (T.pts 1))
    (hcomm : CommAngles T) (hr : T.angleAt 0 ≠ Real.pi / 4) (he : T.angleAt 0 ≠ Real.pi / 3) :
    cSet T = {shape T, ({T.angleAt 0, Real.pi / 2 - T.angleAt 0, Real.pi / 2} : Multiset ℝ)} ∧ cT T = 2 := by
  obtain ⟨hA, ⟨D1, hD1, hT1⟩, ⟨D2, hD2, hT2⟩, -⟩ := thm53_c_isosceles T hiso hcomm hr he
  obtain ⟨b1, b2⟩ := iso_base_angles T hiso
  have hpi := Real.pi_pos
  have hpos0 := Erdos634.MarchFlank.cornerAngle_pos T 0
  have hpos2 := Erdos634.MarchFlank.cornerAngle_pos T 2
  have hs := angle_sum3 T
  have hsT : shape T = {T.angleAt 0, T.angleAt 0, Real.pi - 2 * T.angleAt 0} := by
    unfold shape; rw [b1]
    have : T.angleAt 2 = Real.pi - 2 * T.angleAt 0 := by rw [b1] at hs; linarith
    rw [this]
  have hlt : T.angleAt 0 < Real.pi / 2 := by
    have : T.angleAt 2 = Real.pi - 2 * T.angleAt 0 := by rw [b1] at hs; linarith
    linarith [hpos2, show 0 < T.angleAt 2 from hpos2]
  have hset : cSet T = {shape T, ({T.angleAt 0, Real.pi / 2 - T.angleAt 0, Real.pi / 2} : Multiset ℝ)} := by
    apply Set.Subset.antisymm
    · rintro m ⟨N, D, hD, rfl⟩
      rcases hA N D hD with h | h
      · left; rw [shape_of_tileAngles D h, hsT]
      · right; exact shape_of_tileAngles D h
    · rintro m (rfl | rfl)
      · exact ⟨1, D1, hD1, by rw [shape_of_tileAngles D1 hT1, hsT]⟩
      · exact ⟨2, D2, hD2, shape_of_tileAngles D2 hT2⟩
  have hdist : shape T ≠ ({T.angleAt 0, Real.pi / 2 - T.angleAt 0, Real.pi / 2} : Multiset ℝ) := by
    intro h
    rw [hsT] at h
    have hm : Real.pi / 2 ∈ ({T.angleAt 0, T.angleAt 0, Real.pi - 2 * T.angleAt 0} : Multiset ℝ) := by
      rw [h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with h | h | h
    · linarith
    · linarith
    · exact hr (by linarith)
  refine ⟨hset, ?_⟩
  rw [cT, hset, Set.ncard_pair hdist]

end Erdos634.Laczkovich9

#print axioms Erdos634.Laczkovich9.thm53_cT_le_two
#print axioms Erdos634.Laczkovich9.thm53_cT_scalene
#print axioms Erdos634.Laczkovich9.thm53_cT_right_isosceles
#print axioms Erdos634.Laczkovich9.thm53_cT_isosceles
