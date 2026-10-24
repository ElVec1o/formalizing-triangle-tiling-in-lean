import Mathlib
import Erdos634.Draft.LaczFormal23Z
import Erdos634.Draft.LaczFormal1990Z2

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part ZA: Theorem 23 for similar tiles, assembled

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 23, p.300; DCG 48 (2012) Theorem 3.6), Beeson-Zhang.
`thm23_similar_unit` (`Rect 1 H`) and `thm23_similar` (any rectangle `pgramSet O u w`, `u perp w`): see the header of part Z.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.RegionDissection

namespace Erdos634.Laczkovich.L23ZA

open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L23F (vtx cnt origin_vertex total_cnt)
open Erdos634.Laczkovich.L23U (thm23_arith T4q)
open Erdos634.Laczkovich.L23Z (conj_data_S)
open Erdos634.Laczkovich.L23Y (SimilarRegionDissection labOf labOf_spec)
open Erdos634.Laczkovich.L23L (angleAt_sum)
open Erdos634.Laczkovich.L23V (T4pi sumA_of nrA_of T4pi_of)

theorem thm23_similar_unit {N : ℕ} (C : SimilarRegionDissection N) {H : ℝ} (hH : 0 < H) (hreg : C.region = Rect 1 H) :
    (∃ l, angleAt C.model l = Real.pi / 2) ∨
      ∃ σ : Equiv.Perm (Fin 3), T4pi (angleAt C.model (σ 0)) (angleAt C.model (σ 1)) (angleAt C.model (σ 2)) := by
  classical
  by_cases hr : ∃ l, angleAt C.model l = Real.pi / 2
  · exact Or.inl hr
  right
  push Not at hr
  obtain ⟨n, A, hn, hA, haA, hfam⟩ := conj_data_S C hH hreg hr
  have hlab : ∀ i k, angleAt (C.tile i) k = (fun l => angleAt C.model l) (labOf C i k) :=
    fun i k => labOf_spec C i k
  obtain ⟨h0, hs0⟩ := origin_vertex (R := C.toRegionDissection) (lab := labOf C)
    (a := fun l => angleAt C.model l) one_pos hH hreg hlab
  have hsumA : A 0 + A 1 + A 2 = n :=
    sumA_of hn A (fun l => angleAt C.model l) haA (angleAt_sum C.model)
  have hnrA : ∀ l, 2 * A l ≠ n := nrA_of hn A (fun l => angleAt C.model l) haA hr
  have htot : ∀ l, ∑ V : ↥(vtx C.toRegionDissection), cnt C.toRegionDissection (labOf C) V.1 l =
      ∑ V : ↥(vtx C.toRegionDissection), cnt C.toRegionDissection (labOf C) V.1 0 := by
    intro l
    rw [Finset.sum_coe_sort (vtx C.toRegionDissection) (fun V => cnt C.toRegionDissection (labOf C) V l),
      Finset.sum_coe_sort (vtx C.toRegionDissection) (fun V => cnt C.toRegionDissection (labOf C) V 0),
      total_cnt, total_cnt]
  have hconj : ∀ m : ℕ, m.Coprime (4 * n) → m % 4 = 1 → ∃ t : Fin 3 → ℕ,
      ((∀ l, t l = (A l * m) % n) ∨ (∀ l, t l = n - (A l * m) % n)) ∧ ∑ l, t l = n ∧
      (∀ V : ↥(vtx C.toRegionDissection),
        2 * ∑ l, cnt C.toRegionDissection (labOf C) V.1 l * t l = n ∨
        2 * ∑ l, cnt C.toRegionDissection (labOf C) V.1 l * t l = 2 * n ∨
        2 * ∑ l, cnt C.toRegionDissection (labOf C) V.1 l * t l = 4 * n) ∧
      2 * ∑ l, cnt C.toRegionDissection (labOf C) (⟨0, h0⟩ : ↥(vtx C.toRegionDissection)).1 l * t l = n := by
    intro m hm hm4
    obtain ⟨t, hs, hsum, hV, ho⟩ := hfam m hm hm4
    exact ⟨t, hs, hsum, fun V => hV V.1 V.2, ho⟩
  obtain ⟨ρ, hρ⟩ := thm23_arith (X := ↥(vtx C.toRegionDissection)) n A
    (fun (V : ↥(vtx C.toRegionDissection)) l => cnt C.toRegionDissection (labOf C) V.1 l) ⟨0, h0⟩ hn hA hsumA
    hnrA htot hconj
  exact ⟨ρ, T4pi_of A (fun l => angleAt C.model l) haA ρ hρ⟩


open Erdos634.Laczkovich.L1990Z in
noncomputable def simS {N : ℕ} (C : SimilarRegionDissection N) (A : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hc : 0 < c)
    (v : Plane) : SimilarRegionDissection N where
  toRegionDissection := mapRA (simE A c hc.ne' v) C.toRegionDissection
  model := C.model
  tiles_similar := fun i => ⟨labOf C i, fun k => by
    show angleAt (mapTriA (simE A c hc.ne' v) (C.tile i)) k = _
    rw [angleAt_mapTriA A c hc v]
    exact labOf_spec C i k⟩

theorem pgram_pos_S {N : ℕ} (R : RegionDissection N) (O u w : Plane)
    (hreg : R.region = Erdos634.Draft.LaczFormal.Thm21.pgramSet O u w) : 0 < N := by
  have hO : O ∈ R.region := by
    rw [hreg]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  rw [← R.covers] at hO
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hO
  exact Fin.pos i

/-- **Theorem 23 of Laczkovich (1990), SIMILAR tiles, arbitrary rectangle.** -/
theorem thm23_similar {N : ℕ} (C : SimilarRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0)
    (hreg : C.region = Erdos634.Draft.LaczFormal.Thm21.pgramSet O u w) :
    (∃ l, angleAt C.model l = Real.pi / 2) ∨
      ∃ σ : Equiv.Perm (Fin 3), T4pi (angleAt C.model (σ 0)) (angleAt C.model (σ 1)) (angleAt C.model (σ 2)) := by
  have hN := pgram_pos_S C.toRegionDissection O u w hreg
  obtain ⟨A, c, hc, v, h', hh', himg⟩ := Erdos634.Laczkovich.L1990Z.sim_pgram O u w hu hw hperp
  have hreg' : (simS C A c hc v).region = Rect 1 h' := by
    show Erdos634.Laczkovich.L1990Z.simE A c hc.ne' v '' C.region = _
    rw [hreg, himg]
  rcases thm23_similar_unit (simS C A c hc v) hh' hreg' with ⟨l, hl⟩ | ⟨σ, hσ⟩
  · exact Or.inl ⟨l, hl⟩
  · exact Or.inr ⟨σ, hσ⟩

/-- A congruent dissection is a similar one. -/
noncomputable def ofCongruent {N : ℕ} (C : CongruentRegionDissection N) : SimilarRegionDissection N where
  toRegionDissection := C.toRegionDissection
  model := C.model
  tiles_similar := fun i => ⟨Erdos634.Laczkovich.L1990S.tauOf C i, fun k =>
    (Erdos634.Laczkovich.L1990S.tauOf_spec C i k).1⟩

/-- **Witness**: the hypotheses of `thm23_similar_unit` are satisfied (the two-triangle dissection of the unit square). -/
theorem witness_thm23_similar :
    (∃ l, angleAt (ofCongruent Erdos634.Laczkovich.L1990Z.sqC).model l = Real.pi / 2) ∨
      ∃ σ : Equiv.Perm (Fin 3), T4pi (angleAt (ofCongruent Erdos634.Laczkovich.L1990Z.sqC).model (σ 0))
        (angleAt (ofCongruent Erdos634.Laczkovich.L1990Z.sqC).model (σ 1))
        (angleAt (ofCongruent Erdos634.Laczkovich.L1990Z.sqC).model (σ 2)) :=
  thm23_similar_unit (ofCongruent Erdos634.Laczkovich.L1990Z.sqC) one_pos Erdos634.Laczkovich.L1990Z.sqC_region

end Erdos634.Laczkovich.L23ZA

#print axioms Erdos634.Laczkovich.L23ZA.thm23_similar
#print axioms Erdos634.Laczkovich.L23Z.conj_data_S
