-- Draft/LaczFormalDM140T51b.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, ingredient A4c `E_kill_S`:
--   Condition (E) (Farkas killing form) for SIMILAR pieces dissecting a TRIANGLE.  The argument of `LaczFormalCondE2.E_kill` uses only
--   (1) the count identity  sum_{P} cnt P l = N  (each tile has one corner of each model type) and (2) the vertex angle sums in {pi, 2 pi}
--   at non-corner vertices.  Neither uses equal areas, so the port to `RG.SimRD` is the literal one (`ssum_cnt_vtx`, `svertex_A`).
--   Consequence for the two printed survivors (4,6,14)/24, (4,2,18)/24 of Lemma 5.2 / eqs (5),(6):
--    * (4,2,18)/24 is killed by Y = (2,1,-3) unless the target has an angle >= 18 pi/24 (`kill_4_2_18`); residual `Residual_4_2_18`.
--    * (4,6,14)/24: cert1 + cert2 force Y = 0 (`no_farkas_4_6_14`), so the Farkas argument gives NOTHING for any target; residual `Residual_4_6_14`.
--   (Printed proof: "the argument of [Combinatorica 1990, pp. 299-300] applies", a rectangle argument; not reproduced here.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1; Condition (E)), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4a
import Erdos634.Draft.LaczFormalCondE2

open scoped BigOperators Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.T51b

variable {N : ℕ}

/-- **Condition (E), killing form, similar pieces, triangle target.**  Model angles `a_i pi/n` (order `σ`), target angles `u_j pi/n` (order `σt`);
if integer `Y` satisfies cert1 (every vertex vector with `a·c ∈ {n,2n}` has `Y·c ≥ 0`), cert2 (`∑ Y ≤ 0`), cert3 (every triple of corner vectors has
`Y·(f_0+f_1+f_2) > 0`), then no `SimRD` of the triangle `T` exists.  No equal-area hypothesis is used (only angles). -/
theorem E_kill_S (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (n : ℕ) (hn : 0 < n) (a u : Fin 3 → ℕ) (Y : Fin 3 → ℤ)
    (σ σt : Equiv.Perm (Fin 3))
    (hm : ∀ i, D.model.angleAt (σ i) = a i * Real.pi / n)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / n)
    (cert1 : ∀ c : Fin 3 → ℕ, (∑ i, a i * c i = n ∨ ∑ i, a i * c i = 2 * n) → 0 ≤ ∑ i, Y i * (c i : ℤ))
    (cert2 : ∑ i, Y i ≤ 0)
    (cert3 : ∀ f : Fin 3 → Fin 3 → ℕ, (∀ j, ∑ i, a i * f j i = u j) →
      0 < ∑ j, ∑ i, Y i * (f j i : ℤ)) : False := by
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨P, hPc, τ, hτ, hτv⟩ := exists_convpoly_of_tri' T
  have hreg' : D.region = P.carrier := hreg.trans hPc.symm
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg'
  obtain ⟨idx, hidxA⟩ := D.exists_idx
  set V := vtxSet D.toRegionDissection with hV
  set cor : Fin 3 → Plane := fun k => P.v (k + 1) with hcor
  have hcorV : ∀ k, cor k ∈ V := fun k =>
    mem_vtxSet.mpr (poly_vertex_is_tile_vertex D.toRegionDissection P hreg' (k + 1))
  have hinj0 : Function.Injective cor := convpoly3_inj P
  have hcorA : ∀ k, sAsum D idx (cor k) = T.angleAt (τ (k + 1)) := fun k => by
    rw [hcor]; simp only
    rw [scorner_A D P hreg' idx hidxA k (poly_vertex_is_tile_vertex D.toRegionDissection P hreg' (k + 1)), hτ]
  set ρ : Equiv.Perm (Fin 3) := (Equiv.addRight (1 : Fin 3)).trans τ with hρ
  have hρA : ∀ i, sAsum D idx (cor i) = T.angleAt (ρ i) := fun i => by
    rw [hcorA i]; rfl
  set cor' : Fin 3 → Plane := fun j => cor (ρ.symm (σt j)) with hcor'
  have hinj : Function.Injective cor' := hinj0.comp (ρ.symm.injective.comp σt.injective)
  have hcA' : ∀ j, sAsum D idx (cor' j) = u j * Real.pi / n := fun j => by
    simp only [hcor']
    rw [hρA, Equiv.apply_symm_apply, ht j]
  set c : Plane → Fin 3 → ℕ := fun X i => scnt D idx X (σ i) with hc
  have hconv : ∀ X, sAsum D idx X = ((∑ i, a i * c X i : ℕ) : ℝ) * Real.pi / n := by
    intro X
    unfold sAsum
    rw [← Equiv.sum_comp σ (fun l => (scnt D idx X l : ℝ) * D.model.angleAt l)]
    push_cast
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hm i]; simp only [hc]; ring
  have hcast : ∀ (X K : ℕ), (X : ℝ) * Real.pi / n = K * Real.pi → X = K * n := by
    intro X K h
    have : (X : ℝ) = K * n := by
      field_simp at h
      nlinarith
    exact_mod_cast this
  refine LaczFormal.lp_core V c Y N cor' hinj (fun j => hcorV _) (fun i => ssum_cnt_vtx D idx (σ i)) ?_ cert2 ?_
  · intro X hX hnc
    have hvert : ∃ j k, (D.tile j).pts k = X := mem_vtxSet.mp hX
    refine cert1 (c X) ?_
    have key : sAsum D idx X = Real.pi ∨ sAsum D idx X = 2 * Real.pi := by
      rcases svertex_A D P hreg' idx hidxA hvert with ⟨-, h | h⟩ | ⟨-, h | ⟨k, hk, -⟩⟩
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl h
      · exfalso
        exact absurd (by simp [hcor', hk, hcor]) (hnc (σt.symm (ρ k)))
    rw [hconv X] at key
    rcases key with h | h
    · left
      have := hcast (∑ i, a i * c X i) 1 (by rw [h]; simp); simpa using this
    · right
      have := hcast (∑ i, a i * c X i) 2 (by rw [h]; push_cast; ring); simpa [mul_comm] using this
  · refine cert3 (fun j => c (cor' j)) ?_
    intro j
    have h := hcA' j
    rw [hconv] at h
    have hX : ((∑ i, a i * c (cor' j) i : ℕ) : ℝ) = (u j : ℝ) := by
      field_simp at h
      exact h
    exact_mod_cast hX

/-! ### The two survivors (a/n triples (4,6,14)/24 and (4,2,18)/24) -/

/-- Farkas certificate `Y = (2,1,-3)` for the tile `(4,2,18)/24`: cert1 and cert2 hold unconditionally. -/
theorem cert12_4_2_18 :
    (∀ c : Fin 3 → ℕ, (∑ i, (![4, 2, 18] : Fin 3 → ℕ) i * c i = 24 ∨ ∑ i, (![4, 2, 18] : Fin 3 → ℕ) i * c i = 2 * 24) →
      0 ≤ ∑ i, (![2, 1, -3] : Fin 3 → ℤ) i * (c i : ℤ)) ∧ (∑ i, (![2, 1, -3] : Fin 3 → ℤ) i ≤ 0) := by
  refine ⟨fun c h => ?_, by simp [Fin.sum_univ_three]⟩
  simp only [Fin.sum_univ_three] at h ⊢
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  simp
  omega

/-- cert3 for `(4,2,18)/24` holds as soon as every target angle `u_j` is `< 18` (i.e. `< 3 pi/4`). -/
theorem cert3_4_2_18 (u : Fin 3 → ℕ) (hu : ∑ j, u j = 24) (hlt : ∀ j, u j < 18) :
    ∀ f : Fin 3 → Fin 3 → ℕ, (∀ j, ∑ i, (![4, 2, 18] : Fin 3 → ℕ) i * f j i = u j) →
      0 < ∑ j, ∑ i, (![2, 1, -3] : Fin 3 → ℤ) i * (f j i : ℤ) := by
  intro f hf
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
  have l0 := hlt 0; have l1 := hlt 1; have l2 := hlt 2
  simp only [Fin.sum_univ_three] at h0 h1 h2 hu ⊢
  try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  simp
  omega

/-- The (4,2,18)/24 survivor is killed for similar pieces unless some target angle is `>= 18 pi/24`. -/
theorem kill_4_2_18 (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (σ σt : Equiv.Perm (Fin 3)) (u : Fin 3 → ℕ)
    (hm : ∀ i, D.model.angleAt (σ i) = (![4, 2, 18] : Fin 3 → ℕ) i * Real.pi / 24)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / 24) (hu : ∑ j, u j = 24) (hlt : ∀ j, u j < 18) : False :=
  E_kill_S D T hreg 24 (by norm_num) _ u _ σ σt hm ht cert12_4_2_18.1 cert12_4_2_18.2 (cert3_4_2_18 u hu hlt)

/-- **The Farkas argument is empty for (4,6,14)/24:** cert1 and cert2 force `Y = 0`, for any target. -/
theorem no_farkas_4_6_14 (Y : Fin 3 → ℤ)
    (cert1 : ∀ c : Fin 3 → ℕ, (∑ i, (![4, 6, 14] : Fin 3 → ℕ) i * c i = 24 ∨ ∑ i, (![4, 6, 14] : Fin 3 → ℕ) i * c i = 2 * 24) →
      0 ≤ ∑ i, Y i * (c i : ℤ))
    (cert2 : ∑ i, Y i ≤ 0) : Y = 0 := by
  have a1 := cert1 ![1, 1, 1] (Or.inl (by simp [Fin.sum_univ_three]))
  have a2 := cert1 ![0, 4, 0] (Or.inl (by simp [Fin.sum_univ_three]))
  have a3 := cert1 ![6, 0, 0] (Or.inl (by simp [Fin.sum_univ_three]))
  have a4 := cert1 ![0, 1, 3] (Or.inr (by simp [Fin.sum_univ_three]))
  simp only [Fin.sum_univ_three] at a1 a2 a3 a4 cert2
  simp at a1 a2 a3 a4
  funext i
  fin_cases i <;> simp <;> omega

/-- **Exact residual of the two survivors** (a similar dissection of a triangle `T`, model angles as listed, no Farkas/Condition-(E) kill available):
`(4,6,14) pi/24` with ANY target, or `(4,2,18) pi/24` with a target angle `>= 18 pi/24` (then `u = (2,4,18)` or `(2,2,20)` or `(1,.,.)`-types).
The printed proof discharges these only by citing the rectangle argument of Combinatorica 10 (1990) pp. 299-300. -/
def Residual51b : Prop :=
  ∃ (N : ℕ) (D : SimRD N) (T : Tri) (σ σt : Equiv.Perm (Fin 3)) (u : Fin 3 → ℕ), D.region = T.carrier ∧ ∑ j, u j = 24 ∧
    (∀ j, T.angleAt (σt j) = u j * Real.pi / 24) ∧
    ((∀ i, D.model.angleAt (σ i) = (![4, 6, 14] : Fin 3 → ℕ) i * Real.pi / 24) ∨
     ((∀ i, D.model.angleAt (σ i) = (![4, 2, 18] : Fin 3 → ℕ) i * Real.pi / 24) ∧ ∃ j, 18 ≤ u j))

end Erdos634.Draft.LaczFormal.T51b

#print axioms Erdos634.Draft.LaczFormal.T51b.E_kill_S
#print axioms Erdos634.Draft.LaczFormal.T51b.kill_4_2_18
#print axioms Erdos634.Draft.LaczFormal.T51b.no_farkas_4_6_14
