import Mathlib
import Erdos634.Draft.Wk65D
import Erdos634.Draft.Wk62N
import Erdos634.Draft.Wk64Q

/-!
# Wk65E: regular tilings, bookkeeping of the labels `(p_i, r_i)` and of equation (4) (atom T3-0f)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich (DCG 19 (1998), proof of Theorem 3: "by permuting the angles we may assume p_i = q_i").
* `regular_pair`: `not Irregular D idx` gives two distinct model angle indices `l, l'` with `scnt X l = scnt X l'` at every tile vertex, and a third index `l''`.
* `sAsum_reg`: at such a vertex `sAsum = p (pi - gamma) + r gamma` with `p = scnt X l`, `r = scnt X l''`, `gamma = D.model.angleAt l''`.
* `gamma_bounds`: `0 < gamma < pi`.
* `sum_others`: summing a function over `vtxSet D` splits into the corners (an injective image of `P.v`) and the other tile vertices, which are indexed by `Fin m'`.
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open MeasureTheory
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)

theorem sum3_perm (f : Fin 3 → ℝ) (l l' l'' : Fin 3) (h1 : l ≠ l') (h2 : l ≠ l'') (h3 : l' ≠ l'') :
    ∑ k, f k = f l + f l' + f l'' := by
  fin_cases l <;> fin_cases l' <;> fin_cases l'' <;>
    first
    | (exfalso; simp_all; done)
    | (simp [Fin.sum_univ_three]; try ring)

theorem exists_third : ∀ l l' : Fin 3, l ≠ l' → ∃ l'' : Fin 3, l ≠ l'' ∧ l' ≠ l'' := by decide

theorem regular_pair {N : ℕ} (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (hreg : ¬ Irregular D idx) :
    ∃ l l' l'' : Fin 3, l ≠ l' ∧ l ≠ l'' ∧ l' ≠ l'' ∧
      ∀ X ∈ vtxSet D.toRegionDissection, scnt D idx X l = scnt D idx X l' := by
  unfold Irregular at hreg
  push Not at hreg
  obtain ⟨l, l', hne, h⟩ := hreg
  obtain ⟨l'', h1, h2⟩ := exists_third l l' hne
  exact ⟨l, l', l'', hne, h1, h2, h⟩

theorem angle_sum_model {N : ℕ} (D : SimRD N) (l l' l'' : Fin 3) (h1 : l ≠ l') (h2 : l ≠ l'') (h3 : l' ≠ l'') :
    D.model.angleAt l + D.model.angleAt l' + D.model.angleAt l'' = Real.pi := by
  rw [← sum3_perm (fun k => D.model.angleAt k) l l' l'' h1 h2 h3, Fin.sum_univ_three]
  exact Erdos634.Draft.LaczFormal.angleAt_sum D.model

theorem angle_pos_model {N : ℕ} (D : SimRD N) (l : Fin 3) : 0 < D.model.angleAt l :=
  Erdos634.MarchFlank.cornerAngle_pos D.model l

theorem gamma_bounds {N : ℕ} (D : SimRD N) (l l' l'' : Fin 3) (h1 : l ≠ l') (h2 : l ≠ l'') (h3 : l' ≠ l'') :
    0 < D.model.angleAt l'' ∧ D.model.angleAt l'' < Real.pi := by
  have := angle_sum_model D l l' l'' h1 h2 h3
  have a := angle_pos_model D l
  have b := angle_pos_model D l'
  have c := angle_pos_model D l''
  exact ⟨c, by linarith⟩

theorem sAsum_reg {N : ℕ} (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (l l' l'' : Fin 3)
    (h1 : l ≠ l') (h2 : l ≠ l'') (h3 : l' ≠ l'') (X : Plane) (hX : scnt D idx X l = scnt D idx X l') :
    sAsum D idx X = (scnt D idx X l : ℝ) * (Real.pi - D.model.angleAt l'') + (scnt D idx X l'' : ℝ) * D.model.angleAt l'' := by
  unfold sAsum
  rw [sum3_perm (fun k => (scnt D idx X k : ℝ) * D.model.angleAt k) l l' l'' h1 h2 h3]
  have hs := angle_sum_model D l l' l'' h1 h2 h3
  have hX' : (scnt D idx X l : ℝ) = (scnt D idx X l' : ℝ) := by exact_mod_cast hX
  rw [← hX']
  have : D.model.angleAt l' = Real.pi - D.model.angleAt l'' - D.model.angleAt l := by linarith
  rw [this]
  ring

/-- sum over an arbitrary finset enumerated by `Fin card` -/
theorem sum_enum {M : Type*} [AddCommMonoid M] (O : Finset Plane) (g : Plane → M) :
    ∑ X ∈ O, g X = ∑ i : Fin O.card, g (O.equivFin.symm i).1 := by
  rw [← Finset.sum_coe_sort O g]
  exact (Equiv.sum_comp O.equivFin.symm (fun x : O => g x.1)).symm

/-- the split of the sum over all tile vertices into corners and the others -/
theorem sum_split {M : Type*} [AddCommMonoid M] {m : ℕ} (P : SimpleLoop (m + 3)) (hinj : Function.Injective P.v)
    (V : Finset Plane) (hV : ∀ j, P.v j ∈ V) (g : Plane → M) :
    ∑ X ∈ V, g X = ∑ j, g (P.v j) + ∑ X ∈ V \ Finset.univ.image P.v, g X := by
  have hsub : Finset.univ.image P.v ⊆ V := by
    intro X hX
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hX
    exact hV j
  rw [← Finset.sum_sdiff hsub, add_comm, Finset.sum_image (fun a _ b _ h => hinj h)]

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.regular_pair
#print axioms Erdos634.Draft.Wk65.sAsum_reg
#print axioms Erdos634.Draft.Wk65.sum_split
