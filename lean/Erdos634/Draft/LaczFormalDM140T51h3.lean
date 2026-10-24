import Mathlib
import Erdos634.Draft.LaczFormalDM140T51h2

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1: the survivors and `(4,10,10)/24`, with NO normalisation hypotheses (part h3)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990) pp.299-300; DM 140 (1995) Thm 5.1), Beeson-Zhang.

`normalize`: every `SimRD` of a triangle `T` is carried by a similarity to a `SimRD` (same model) of a triangle `T'` with the same corner angles,
`T'` standing on the x-axis with third vertex above and all vertex coordinates in `cotFieldS (modelAngles model)`.
`thm51_survivors_dead_unc` and `kill_4_10_10_unc` are `T51f9.thm51_survivors_dead_geo`, `T51g.kill_4_10_10` with the three normalisation
hypotheses discharged.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement Erdos634.CertCoord
open Erdos634.Laczkovich.L1990Z (simE angleAt_mapTriA mapTriA mapTriA_carrier)
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal.T51h1 Erdos634.Draft.LaczFormal.T51h2
open Erdos634.Draft.LaczFormal.T51e (TriConjData)

namespace Erdos634.Draft.LaczFormal.T51h3

variable {N : ℕ}

theorem normalize (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) :
    ∃ (D' : SimRD N) (T' : Tri), D'.region = T'.carrier ∧ D'.model = D.model ∧ (∀ j, T'.angleAt j = T.angleAt j) ∧
      (T'.pts 1 - T'.pts 0) 1 = 0 ∧ T'.pts 0 1 ≤ T'.pts 2 1 ∧
      ∀ k v, T'.pts k v ∈ cotFieldS (modelAngles D'.model) := by
  obtain ⟨A, c, hc, v, h0, h1, hy⟩ := norm_sim T
  have he : ∀ (T : Tri) (k : Fin 3), (mapTriA (simE A c hc.ne' v) T).angleAt k = T.angleAt k :=
    fun T k => angleAt_mapTriA A c hc v T k
  refine ⟨simRD D (simE A c hc.ne' v) he, mapTriA (simE A c hc.ne' v) T, ?_, rfl, fun j => he T j, ?_, ?_, ?_⟩
  · rw [simRD_region, hreg, mapTriA_carrier]
  · rw [h1, h0]; simp [mkPt_one]
  · rw [h0]; simp [mkPt_one]; exact hy.le
  · refine coords_of_cot _ _ h0 h1 hy ?_ ?_
    · rw [he]; exact lcot_target_mem D T hreg 0
    · rw [he]; exact lcot_target_mem D T hreg 1

theorem pos_of_region (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    exfalso
    have : T.pts 0 ∈ T.carrier := subset_convexHull ℝ _ ⟨0, rfl⟩
    rw [← hreg, ← D.covers] at this
    simp at this
  · exact h

/-- **The two survivors of Thm 5.1 are dead (similar pieces, arbitrary triangle target), with no normalisation hypothesis.** -/
theorem thm51_survivors_dead_unc (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (σ σt : Equiv.Perm (Fin 3)) (u : Fin 3 → ℕ)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / 24) (hu : ∑ j, u j = 24)
    (hnot : ∀ m : Fin 3 → ℕ, (m = ![4, 6, 14] ∨ m = ![4, 2, 18]) → ¬ (∃ ρ : Equiv.Perm (Fin 3), ∀ j, u j = m (ρ j))) :
    ((∀ i, D.model.angleAt (σ i) = (![4, 6, 14] : Fin 3 → ℕ) i * Real.pi / 24) → False) ∧
    ((∀ i, D.model.angleAt (σ i) = (![4, 2, 18] : Fin 3 → ℕ) i * Real.pi / 24) → False) := by
  obtain ⟨D', T', hr, hm, hang, hb, hup, hTF⟩ := normalize D T hreg
  have := Erdos634.Draft.LaczFormal.T51f9.thm51_survivors_dead_geo D' (pos_of_region D T hreg) T' hr hb hup hTF σ σt u
    (fun j => by rw [hang]; exact ht j) hu hnot
  rw [hm] at this
  exact this

theorem geo_conj_b (D : SimRD N) (hN : 0 < N) (T : Tri) (hreg : D.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles D.model)) (σ : Equiv.Perm (Fin 3)) (a a' : Fin 3 → ℕ)
    (ha : ∀ i, 0 < a i ∧ a i < 24) (hm : ∀ i, D.model.angleAt (σ i) = a i * Real.pi / 24)
    (h5 : ∑ i, (a i * 5) % 24 = 24) (ha' : ∀ i, a' i = (a i * 5) % 24) : TriConjData D T σ 24 a' := by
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
  · have : (fun i => t (σ i)) = a' := by
      funext i; rw [h (σ i), ha' i]; simp
    rwa [this] at hc
  · exfalso
    have e : ∑ i, t (σ i) = ∑ i, (24 - (a i * 5) % 24) :=
      Finset.sum_congr rfl (fun i _ => by rw [h (σ i)]; simp)
    rw [hsum'] at e
    have hlt : ∀ i, (a i * 5) % 24 < 24 := fun i => Nat.mod_lt _ (by norm_num)
    simp only [Fin.sum_univ_three] at e h5
    have := hlt 0; have := hlt 1; have := hlt 2
    omega

/-- **`(4,10,10)/24` with no normalisation hypothesis**: the target is a permutation of the model (case (i)). -/
theorem kill_4_10_10_unc (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (σ σt : Equiv.Perm (Fin 3)) (u : Fin 3 → ℕ)
    (hm : ∀ i, D.model.angleAt (σ i) = (![4, 10, 10] : Fin 3 → ℕ) i * Real.pi / 24)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / 24) (hu : ∑ j, u j = 24) :
    (u 0 = 4 ∧ u 1 = 10 ∧ u 2 = 10) ∨ (u 0 = 10 ∧ u 1 = 4 ∧ u 2 = 10) ∨ (u 0 = 10 ∧ u 1 = 10 ∧ u 2 = 4) := by
  obtain ⟨D', T', hr, hmo, hang, hb, hup, hTF⟩ := normalize D T hreg
  have hm2 : ∀ i, D'.model.angleAt (σ i) = (![4, 10, 10] : Fin 3 → ℕ) i * Real.pi / 24 := by
    intro i; rw [hmo]; exact hm i
  have hconj := geo_conj_b D' (pos_of_region D T hreg) T' hr hb hup hTF σ ![4, 10, 10] ![20, 2, 2]
    (fun i => by fin_cases i <;> simp) hm2 (by simp [Fin.sum_univ_three]) (fun i => by fin_cases i <;> simp)
  exact Erdos634.Draft.LaczFormal.T51g.kill_4_10_10 D' T' hr σ σt u hm2 (fun j => by rw [hang]; exact ht j) hu hconj

end Erdos634.Draft.LaczFormal.T51h3

#print axioms Erdos634.Draft.LaczFormal.T51h3.thm51_survivors_dead_unc
#print axioms Erdos634.Draft.LaczFormal.T51h3.kill_4_10_10_unc
