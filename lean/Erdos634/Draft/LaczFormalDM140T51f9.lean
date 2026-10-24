import Mathlib
import Erdos634.Draft.LaczFormalDM140T51f8

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, survivors (4,6,14)/24 and (4,2,18)/24: conditional only on the geometric normalisation

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990) pp.299-300; DM 140 (1995) Thm 5.1), Beeson-Zhang.

`T51e.thm51_survivors_dead_of_conj` needed the hypothesis `TriConjData` for `k = 5`.  Part `T51f8` derives it from the conjugate dissection
(`T51f7`, `T51f5`, `T51f4`, `T51f1`).  Here the two are combined: `thm51_survivors_dead_geo` has NO `TriConjData` hypothesis; its remaining hypotheses are
the geometric normalisation of the target (standing on the x-axis, third vertex above, vertex coordinates in the cotangent field of the model),
which is a similarity-normalisation of `T` (the cotangent-field condition is the statement that the target's corner cotangents lie in
`cotFieldS`; by C1 `T51f1.lcot_mem_of_combo` this holds when the corner angles are integer combinations of the model angles, as the tile identity gives).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal.T51e (TriConjData)

namespace Erdos634.Draft.LaczFormal.T51f9

variable {N : ℕ}

theorem geo_conj (D : SimRD N) (hN : 0 < N) (T : Tri) (hreg : D.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles D.model)) (σ : Equiv.Perm (Fin 3)) (a a' : Fin 3 → ℕ)
    (ha : ∀ i, 0 < a i ∧ a i < 24) (hm : ∀ i, D.model.angleAt (σ i) = a i * Real.pi / 24)
    (h5 : ∑ i, (a i * 5) % 24 ≠ 24) (ha' : ∀ i, a' i = 24 - (a i * 5) % 24) : TriConjData D T σ 24 a' := by
  have hm' : ∀ l, D.model.angleAt l = Real.pi * (a (σ.symm l) : ℕ) / (24 : ℕ) := by
    intro l
    have := hm (σ.symm l)
    rw [Equiv.apply_symm_apply] at this
    rw [this]; push_cast; ring
  obtain ⟨t, hts, hsum, hc⟩ := Erdos634.Draft.LaczFormal.T51f8.triConjData_of_geometry D hN T hreg hbase hup hTF
    (n := 24) (A := fun l => a (σ.symm l)) (by norm_num) (fun l => ha _) hm' 5 (by norm_num) (by norm_num) σ
  have hsum' : ∑ i, t (σ i) = 24 := by
    rw [Equiv.sum_comp σ t]; exact hsum
  rcases hts with h | h
  · exfalso
    apply h5
    have : ∑ i, (a i * 5) % 24 = ∑ i, t (σ i) :=
      Finset.sum_congr rfl (fun i _ => by rw [h (σ i)]; simp)
    exact this.trans hsum'
  · have : (fun i => t (σ i)) = a' := by
      funext i; rw [h (σ i), ha' i]; simp
    rwa [this] at hc

/-- **The two survivors of Thm 5.1 are dead, unconditionally on `TriConjData`** (only the geometric normalisation of the target remains). -/
theorem thm51_survivors_dead_geo (D : SimRD N) (hN : 0 < N) (T : Tri) (hreg : D.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles D.model))
    (σ σt : Equiv.Perm (Fin 3)) (u : Fin 3 → ℕ)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / 24) (hu : ∑ j, u j = 24)
    (hnot : ∀ m : Fin 3 → ℕ, (m = ![4, 6, 14] ∨ m = ![4, 2, 18]) → ¬ (∃ ρ : Equiv.Perm (Fin 3), ∀ j, u j = m (ρ j))) :
    ((∀ i, D.model.angleAt (σ i) = (![4, 6, 14] : Fin 3 → ℕ) i * Real.pi / 24) → False) ∧
    ((∀ i, D.model.angleAt (σ i) = (![4, 2, 18] : Fin 3 → ℕ) i * Real.pi / 24) → False) := by
  obtain ⟨h1, h2⟩ := Erdos634.Draft.LaczFormal.T51e.thm51_survivors_dead_of_conj D T hreg σ σt u ht hu hnot
  refine ⟨fun hm => h1 hm ?_, fun hm => h2 hm ?_⟩
  · exact geo_conj D hN T hreg hbase hup hTF σ ![4, 6, 14] ![4, 18, 2]
      (fun i => by fin_cases i <;> simp) hm (by simp [Fin.sum_univ_three])
      (fun i => by fin_cases i <;> simp)
  · exact geo_conj D hN T hreg hbase hup hTF σ ![4, 2, 18] ![4, 14, 6]
      (fun i => by fin_cases i <;> simp) hm (by simp [Fin.sum_univ_three])
      (fun i => by fin_cases i <;> simp)

end Erdos634.Draft.LaczFormal.T51f9

#print axioms Erdos634.Draft.LaczFormal.T51f9.thm51_survivors_dead_geo
