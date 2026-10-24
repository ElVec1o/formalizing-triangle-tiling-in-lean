-- Draft/LaczFormalDM140T51i14.lean -- Laczkovich (Discrete Math. 140 (1995)) THEOREM 5.3, the clause `s(T) <= 4`: `thm53_sT_le_four` (counting from `shape_cases`).
--   `sSet T` = similarity classes (angle multisets) of models of dissections of `T` into finitely many pieces similar to the model (`SimRD`, any N); `sT T` its cardinality.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i13

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.T51i11
open Erdos634.Draft.LaczFormal.T51i13
open Erdos634.Laczkovich9 (shape shape_perm angle_sum3 eq_of_two_pairs not_all_eq)

namespace Erdos634.Draft.LaczFormal.T51i14

/-- the similarity classes of triangles `Delta` such that `T` is dissected into finitely many triangles similar to `Delta`. -/
def sSet (T : Tri) : Set (Multiset ℝ) :=
  {m | ∃ (N : ℕ) (D : SimRD N), D.region = T.carrier ∧ shape D.model = m}

/-- `s(T)`. -/
noncomputable def sT (T : Tri) : ℕ := (sSet T).ncard

theorem ncard4 (a b c d : Multiset ℝ) : ({a, b, c, d} : Set (Multiset ℝ)).ncard ≤ 4 := by
  have h1 := Set.ncard_insert_le a ({b, c, d} : Set (Multiset ℝ))
  have h2 := Set.ncard_insert_le b ({c, d} : Set (Multiset ℝ))
  have h3 := Set.ncard_insert_le c ({d} : Set (Multiset ℝ))
  have h4 := Set.ncard_singleton d
  omega

theorem thm53_sT_le_four (T : Tri) (hrat : ∀ k, Rt (T.angleAt k)) (hne : ∃ k, T.angleAt k ≠ Real.pi / 3) :
    (sSet T).Finite ∧ sT T ≤ 4 := by
  have hpi := Real.pi_pos
  have hne' := not_all_eq T hne
  have hsum := angle_sum3 T
  have hpos : ∀ k, 0 < T.angleAt k := fun k => Erdos634.MarchFlank.cornerAngle_pos T k
  have key : ∀ sm ∈ sSet T, ∃ (N : ℕ) (D : SimRD N), D.region = T.carrier ∧ shape D.model = sm := fun sm h => h
  by_cases hVII : shape T = tVII
  · -- right isosceles
    have hsub : sSet T ⊆ ({shape T, sA, sB, sC} : Set (Multiset ℝ)) := by
      rintro sm ⟨N, D, hD, rfl⟩
      rcases shape_cases D T hD hrat hne with h | ⟨α, j₁, j₂, hj, h1, h2, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h | h | h⟩
      · left; exact h
      · left
        have hmem : α ∈ shape T := by
          rw [← h1]; unfold shape; fin_cases j₁ <;> simp
        rw [hVII, mem3] at hmem
        rcases hmem with e | e | e
        · rw [h, e, hVII]; congr 1; ring_nf
        · rw [h, e, hVII]; congr 1; ring_nf
        · exfalso
          have h3 := hsum
          have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2
          rw [e] at h1 h2
          fin_cases j₁ <;> fin_cases j₂ <;> simp at hj h1 h2 <;> linarith
      · exfalso; exact ne_IV_VII (h.symm.trans hVII)
      · exfalso; exact ne_V_VII (h.symm.trans hVII)
      · exfalso; exact ne_VI_VII (h.symm.trans hVII)
      · right; left; exact h
      · right; right; left; exact h
      · right; right; right; exact h
    exact ⟨(Set.toFinite _).subset hsub, (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard4 _ _ _ _)⟩
  · set R2 : Set (Multiset ℝ) := {sm | ∃ (α : ℝ) (j₁ j₂ : Fin 3), j₁ ≠ j₂ ∧ T.angleAt j₁ = α ∧ T.angleAt j₂ = α ∧
      sm = {α, Real.pi / 2 - α, Real.pi / 2}} with hR2
    set Z : Set (Multiset ℝ) := {sm | (shape T = tIV ∧ sm = sIV) ∨ (shape T = tV ∧ sm = sV) ∨ (shape T = tVI ∧ sm = sVI)} with hZ
    have hsub : sSet T ⊆ ({shape T} ∪ R2) ∪ Z := by
      rintro sm ⟨N, D, hD, rfl⟩
      rcases shape_cases D T hD hrat hne with h | ⟨α, j₁, j₂, hj, h1, h2, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, -⟩
      · left; left; exact h
      · left; right; exact ⟨α, j₁, j₂, hj, h1, h2, h⟩
      · right; exact Or.inl ⟨h, h'⟩
      · right; exact Or.inr (Or.inl ⟨h, h'⟩)
      · right; exact Or.inr (Or.inr ⟨h, h'⟩)
      · exact absurd h hVII
    have hR2sub : R2.Subsingleton := by
      rintro s1 ⟨α, j₁, j₂, hj, h1, h2, rfl⟩ s2 ⟨β, k₁, k₂, hk, g1, g2, rfl⟩
      have := eq_of_two_pairs T.angleAt hne' j₁ j₂ k₁ k₂ hj (h1.trans h2.symm) hk (g1.trans g2.symm)
      rw [h1, g1] at this
      rw [this]
    have hZsub : Z.Subsingleton := by
      rintro s1 h1 s2 h2
      simp only [hZ, Set.mem_setOf_eq] at h1 h2
      rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩
      · rw [b1, b2]
      · exact absurd (a1.symm.trans a2) ne_IV_V
      · exact absurd (a1.symm.trans a2) ne_IV_VI
      · exact absurd (a2.symm.trans a1) ne_IV_V
      · rw [b1, b2]
      · exact absurd (a1.symm.trans a2) ne_V_VI
      · exact absurd (a2.symm.trans a1) ne_IV_VI
      · exact absurd (a2.symm.trans a1) ne_V_VI
      · rw [b1, b2]
    have hfin : (({shape T} ∪ R2) ∪ Z).Finite :=
      (((Set.finite_singleton _).union hR2sub.finite).union hZsub.finite)
    refine ⟨hfin.subset hsub, ?_⟩
    have c1 : R2.ncard ≤ 1 := (Set.ncard_le_one_iff hR2sub.finite).mpr (fun ha hb => hR2sub ha hb)
    have c2 : Z.ncard ≤ 1 := (Set.ncard_le_one_iff hZsub.finite).mpr (fun ha hb => hZsub ha hb)
    have c3 := Set.ncard_union_le ({shape T} : Set (Multiset ℝ)) R2
    have c4 := Set.ncard_union_le (({shape T} : Set (Multiset ℝ)) ∪ R2) Z
    have c5 := Set.ncard_singleton (shape T)
    have c6 := Set.ncard_le_ncard hsub hfin
    unfold sT
    omega

end Erdos634.Draft.LaczFormal.T51i14

#print axioms Erdos634.Draft.LaczFormal.T51i14.thm53_sT_le_four
