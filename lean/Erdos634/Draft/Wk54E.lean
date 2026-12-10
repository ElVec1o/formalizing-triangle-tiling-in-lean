import Mathlib
import Erdos634.Draft.Wk54D

/-!
# Wk54E: Laczkovich, Combinatorica 10 (1990), Theorem 21: the theorem (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 21, pp. 294-296), Beeson-Zhang (`svertex_A`, `ssum_cnt_vtx`).  See Wk54D for the reading of the statement.

`thm21`: `D : SimRD N`, `P : ConvPoly M`, `D.region = P.carrier`, `alpha <= beta <= gamma` the model angles; then (i) some polygon angle is in the list, or (ii) `r_P = r_Delta <= 1`.
Proof = the print's: `svertex_A` (equations (10)-(12) at every tile vertex), `ssum_cnt_vtx` (counts), `Wk37T20.thm20_iii` (`r_P <= r_Delta`), `Wk54C.thm21_core` (the casework of pp. 295-296).
-/

open scoped Classical

namespace Erdos634.Draft.Wk54E

open Real Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.Graph
open Erdos634.Draft.Wk37L19B Erdos634.Draft.Wk37T20 Erdos634.Draft.Wk54A Erdos634.Draft.Wk54B Erdos634.Draft.Wk54C Erdos634.Draft.Wk54D

theorem thm21 {N M : ℕ} [NeZero M] (D : SimRD N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (α β γ : ℝ) (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (hang : ∃ σ : Equiv.Perm (Fin 3), D.model.angleAt (σ 0) = α ∧ D.model.angleAt (σ 1) = β ∧ D.model.angleAt (σ 2) = γ) :
    (∃ i : Fin M, InList21 α β γ (P.angle i)) ∨ (rPoly P.angle = rAng α β γ ∧ rAng α β γ ≤ 1) := by
  obtain ⟨σ, h0, h1, h2⟩ := hang
  obtain ⟨idx, hidx⟩ := D.exists_idx
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hpi := Real.pi_pos
  -- basic facts on the model angles
  have hα : 0 < α := by rw [← h0]; exact Erdos634.MarchFlank.cornerAngle_pos D.model _
  have hs : α + β + γ = π := by
    rw [← h0, ← h1, ← h2]
    have e : D.model.angleAt (σ 0) + D.model.angleAt (σ 1) + D.model.angleAt (σ 2) = ∑ l, D.model.angleAt l := by
      rw [← Fin.sum_univ_three (fun j => D.model.angleAt (σ j))]
      exact Equiv.sum_comp σ _
    rw [e, Fin.sum_univ_three]
    exact Erdos634.Geometry.cornerAngle_sum D.model
  have hLA : LAng α β γ = LAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) := by
    rw [← h0, ← h1, ← h2]; exact LAng_perm D.model.angleAt σ
  have hrA : rAng α β γ = rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) := by
    unfold rAng; rw [hLA]
  -- the data
  set V := vtxSet D.toRegionDissection with hV
  set S1 : Finset Plane := V.filter (fun v => ∃ i, P.v i = v) with hS1def
  have hS : S1 ⊆ V := Finset.filter_subset _ _
  have hne : S1.Nonempty := ⟨P.v 0, Finset.mem_filter.mpr
    ⟨mem_vtxSet.mpr (poly_vertex_is_tile_vertex D.toRegionDissection P hreg 0), 0, rfl⟩⟩
  set a : Plane → ℕ := fun v => scnt D idx v (σ 0) with ha
  set b : Plane → ℕ := fun v => scnt D idx v (σ 1) with hb
  set c : Plane → ℕ := fun v => scnt D idx v (σ 2) with hc
  have hsum : ∀ v, (a v : ℝ) * α + b v * β + c v * γ = sAsum D idx v := by
    intro v
    rw [sAsum_abc D idx σ v, h0, h1, h2]
  have hab : ∑ v ∈ V, a v = ∑ v ∈ V, b v := by
    simp only [ha, hb]; rw [ssum_cnt_vtx D idx, ssum_cnt_vtx D idx]
  have hbc : ∑ v ∈ V, b v = ∑ v ∈ V, c v := by
    simp only [hb, hc]; rw [ssum_cnt_vtx D idx, ssum_cnt_vtx D idx]
  set δ : Plane → ℝ := fun v => if hv : ∃ i, P.v i = v then P.angle hv.choose else 0 with hδ
  have hδv : ∀ i, δ (P.v i) = P.angle (Classical.choose (⟨i, rfl⟩ : ∃ j, P.v j = P.v i)) := by
    intro i; simp [hδ]
  have hS1ang : ∀ v ∈ S1, ∃ i, P.v i = v ∧ δ v = P.angle i := by
    intro v hv
    obtain ⟨-, hex⟩ := Finset.mem_filter.mp hv
    refine ⟨hex.choose, hex.choose_spec, ?_⟩
    simp only [hδ, dif_pos hex]
  have hS0 : ∀ v ∈ V \ S1, ∃ w : ℕ, (w = 1 ∨ w = 2) ∧ (a v : ℝ) * α + b v * β + c v * γ = w * π := by
    intro v hv
    obtain ⟨hvV, hvn⟩ := Finset.mem_sdiff.mp hv
    have hnot : ¬ ∃ i, P.v i = v := fun h => hvn (Finset.mem_filter.mpr ⟨hvV, h⟩)
    rw [hsum]
    have hvert : ∃ j k, (D.tile j).pts k = v := by
      have h := hvV
      rw [hV] at h
      exact (Erdos634.Draft.LaczFormal.RG.mem_vtxSet).mp h
    rcases svertex_A D P hreg idx hidx hvert with ⟨-, h | h⟩ | ⟨-, h | ⟨k, hk, -⟩⟩
    · exact ⟨2, Or.inr rfl, by rw [h]; push_cast; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [h]; push_cast; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [h]; push_cast; ring⟩
    · exact absurd ⟨k + 1, hk.symm⟩ hnot
  have hS1' : ∀ v ∈ S1, (a v : ℝ) * α + b v * β + c v * γ = δ v ∧ 0 < δ v ∧ δ v < π := by
    intro v hv
    obtain ⟨i, hi, hd⟩ := hS1ang v hv
    subst hi
    rw [hsum, hd, angle_eq_sAsum D P hreg idx hidx i]
    exact ⟨rfl, (polyAngle_bounds P i).1, (polyAngle_bounds P i).2⟩
  have hPD : rPoly P.angle ≤ rAng α β γ := by rw [hrA]; exact thm20_iii D P hreg
  have hD2 : rAng α β γ ≤ 2 := rAng_le_two α β γ
  have hLI : rAng α β γ = 2 → ∀ (x y z w : ℤ), (x : ℝ) * α + y * β + z * γ = w * π → x = w ∧ y = w ∧ z = w := by
    intro hr x y z w hxyz
    have hfin : Module.finrank ℚ (LAng α β γ) = 3 := by
      have := finrank_L_le α β γ
      unfold rAng at hr; omega
    have hLI : LinearIndependent ℚ ![α, β, γ] := by
      rw [linearIndependent_iff_card_eq_finrank_span]
      unfold Set.finrank
      rw [range_vec3]
      simpa using hfin.symm
    have := Fintype.linearIndependent_iff.mp hLI ![(x : ℚ) - w, (y : ℚ) - w, (z : ℚ) - w] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Rat.smul_def]
      push_cast
      linear_combination hxyz - (w : ℝ) * hs)
    have e0 := this 0
    have e1 := this 1
    have e2 := this 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
    refine ⟨?_, ?_, ?_⟩
    · have : (x : ℚ) = w := by linarith
      exact_mod_cast this
    · have : (y : ℚ) = w := by linarith
      exact_mod_cast this
    · have : (z : ℚ) = w := by linarith
      exact_mod_cast this
  have hrat : rPoly P.angle = 0 → rAng α β γ = 1 → (∀ v ∈ S1, ∃ s : ℚ, δ v = s * π) ∧ NoRat α β := by
    intro hP0 hD1
    refine ⟨?_, noRat_of_rAng_one α β γ hs hD1⟩
    intro v hv
    obtain ⟨i, -, hd⟩ := hS1ang v hv
    rw [hd]
    exact angles_rat_of_rPoly_zero P hP0 i
  rcases thm21_core V S1 hS hne a b c hab hbc α β γ hα hαβ hβγ hs δ hS0 hS1' (rPoly P.angle) (rAng α β γ) hPD hD2 hLI hrat with
    ⟨v, hv, hin⟩ | hii
  · obtain ⟨i, -, hd⟩ := hS1ang v hv
    left
    exact ⟨i, by rw [← hd]; exact hin⟩
  · right; exact hii

end Erdos634.Draft.Wk54E

#print axioms Erdos634.Draft.Wk54E.thm21
