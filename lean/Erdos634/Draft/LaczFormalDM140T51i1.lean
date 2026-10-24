-- Draft/LaczFormalDM140T51i1.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, wiring part 1.
--   `stile_identity_vtx`: the tile identity with the vertex data kept (the proof of `RG.stile_identity`, same argument; the conclusion also records the
--   labelling `idx`, `c i l = scnt (corner i) l` and that the vertex found for `hvc` is a tile vertex that is NOT a corner of `T`).
--   `exists_den`: rational angles have a common denominator `n` with `m l = na l * pi / n` and `gcd(na) = 1`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormal4e
import Erdos634.Draft.LaczFormalBZL7d5b

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.KConj
open Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.T51i1

variable {N : ℕ}

set_option maxHeartbeats 1000000 in
theorem stile_identity_vtx (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) :
    ∃ (c : Fin 3 → Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)) (idx : Fin N → Equiv.Perm (Fin 3)),
      (∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) ∧
      (∀ i l, c i l = scnt D idx (T.pts (ρ i)) l) ∧
      (∀ i, T.angleAt (ρ i) = ∑ l, (c i l : ℝ) * D.model.angleAt l) ∧
      (∀ l l' : Fin 3, ∑ i, c i l' < ∑ i, c i l →
        ∃ (X : Plane) (v : ℕ), (v = 1 ∨ v = 2) ∧ (∃ j k, (D.tile j).pts k = X) ∧ (∀ j, X ≠ T.pts j) ∧
          scnt D idx X l < scnt D idx X l' ∧ ∑ k, (scnt D idx X k : ℝ) * D.model.angleAt k = v * Real.pi) := by
  classical
  obtain ⟨P, hPc, τ, hτ, hτv⟩ := exists_convpoly_of_tri' T
  set Dr := D with hDr
  have hreg : Dr.region = P.carrier := hreg.trans hPc.symm
  haveI : HasFansC Dr.toRegionDissection := hasFansC_poly _ P hreg
  obtain ⟨idx, hidxA⟩ := Dr.exists_idx
  set V := vtxSet Dr.toRegionDissection with hV
  set cor : Fin 3 → Plane := fun k => P.v (k + 1) with hcor
  have hcorV : ∀ k, cor k ∈ V := fun k =>
    mem_vtxSet.mpr (poly_vertex_is_tile_vertex Dr.toRegionDissection P hreg (k + 1))
  set S : Finset Plane := Finset.univ.image cor with hS
  have hSV : S ⊆ V := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact hcorV k
  have hinj : Function.Injective cor := convpoly3_inj P
  have hcorA : ∀ k, sAsum Dr idx (cor k) = T.angleAt (τ (k + 1)) := fun k => by
    rw [hcor]; simp only
    rw [scorner_A Dr P hreg idx hidxA k (poly_vertex_is_tile_vertex Dr.toRegionDissection P hreg (k + 1)), hτ]
  refine ⟨fun i l => scnt Dr idx (cor i) l, (Equiv.addRight (1 : Fin 3)).trans τ, idx, hidxA, ?_, ?_, ?_⟩
  · intro i l
    simp only [hcor, hτv]; rfl
  · intro i
    have := hcorA i
    unfold sAsum at this
    simpa using this.symm
  · intro l l' hlt
    have hsumS : ∀ m, ∑ v ∈ S, scnt Dr idx v m = ∑ i, scnt Dr idx (cor i) m := fun m => by
      rw [hS, Finset.sum_image (fun a _ b _ h => hinj h)]
    have hsplit : ∀ m, ∑ v ∈ V \ S, scnt Dr idx v m + ∑ i, scnt Dr idx (cor i) m = N := fun m => by
      rw [← hsumS, Finset.sum_sdiff hSV]; exact ssum_cnt_vtx Dr idx m
    have hlt2 : ∑ v ∈ V \ S, scnt Dr idx v l < ∑ v ∈ V \ S, scnt Dr idx v l' := by
      have h1 := hsplit l; have h2 := hsplit l'
      simp only at hlt
      omega
    obtain ⟨v, hvmem, hv⟩ := Finset.exists_lt_of_sum_lt hlt2
    have hvV : v ∈ V := (Finset.mem_sdiff.mp hvmem).1
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hvmem).2
    have hvert : ∃ j k, (Dr.tile j).pts k = v := mem_vtxSet.mp hvV
    refine ⟨v, ?_⟩
    have hA : ∑ k, (scnt Dr idx v k : ℝ) * D.model.angleAt k = sAsum Dr idx v := rfl
    have hmain : sAsum Dr idx v = Real.pi ∨ sAsum Dr idx v = 2 * Real.pi := by
      rcases svertex_A Dr P hreg idx hidxA hvert with ⟨-, h | h⟩ | ⟨-, h | ⟨k, hk, -⟩⟩
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl h
      · exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk.symm⟩) hvS
    have hnc : ∀ j, v ≠ T.pts j := by
      intro j hj
      apply hvS
      refine Finset.mem_image.mpr ⟨(τ.symm j) - 1, Finset.mem_univ _, ?_⟩
      simp only [hcor, sub_add_cancel, hτv, Equiv.apply_symm_apply]
      exact hj.symm
    rcases hmain with h | h
    · exact ⟨1, Or.inl rfl, hvert, hnc, hv, by rw [hA, h]; simp⟩
    · exact ⟨2, Or.inr rfl, hvert, hnc, hv, by rw [hA, h]; push_cast; ring⟩

/-- Rational angles: a common denominator `n` with `m l = na l pi / n` and `gcd (na) = 1`. -/
theorem exists_den (m : Fin 3 → ℝ) (hq : ∀ l, ∃ q : ℚ, m l = q * Real.pi) (hpos : ∀ l, 0 < m l)
    (hsum : m 0 + m 1 + m 2 = Real.pi) :
    ∃ (n : ℕ) (na : Fin 3 → ℕ), 0 < n ∧ (∀ l, m l = na l * Real.pi / n) ∧
      Nat.gcd (na 0) (Nat.gcd (na 1) (na 2)) = 1 := by
  have hpi := Real.pi_pos
  choose q hq using hq
  have hqpos : ∀ l, 0 < q l := fun l => by
    have := hpos l; rw [hq l] at this
    exact_mod_cast (pos_of_mul_pos_left this hpi.le) 
  set n0 : ℕ := (q 0).den * (q 1).den * (q 2).den with hn0
  have hn0pos : 0 < n0 := by positivity
  have hd : ∀ l, (q l).den ∣ n0 := fun l => by
    fin_cases l
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact Dvd.intro_left _ rfl
  set na0 : Fin 3 → ℕ := fun l => (q l).num.toNat * (n0 / (q l).den) with hna0
  have hmna : ∀ l, m l = na0 l * Real.pi / n0 := by
    intro l
    have hnumZ : (((q l).num.toNat : ℕ) : ℤ) = (q l).num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hqpos l).le)
    have hdn : ((n0 / (q l).den : ℕ) : ℝ) * ((q l).den : ℝ) = n0 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (hd l)]
    have hqr : (q l : ℝ) = ((q l).num : ℝ) / ((q l).den : ℝ) := by
      have := Rat.num_div_den (q l)
      exact_mod_cast this.symm
    have hnumR : (((q l).num.toNat : ℕ) : ℝ) = ((q l).num : ℝ) := by exact_mod_cast hnumZ
    have hdpos : (0 : ℝ) < (q l).den := by exact_mod_cast (q l).den_pos
    have hn0R : (0 : ℝ) < n0 := by exact_mod_cast hn0pos
    rw [hq l, hqr]
    simp only [hna0]
    push_cast
    rw [hnumR]
    field_simp
    rw [← hdn]; ring
  have hsum0 : na0 0 + na0 1 + na0 2 = n0 := by
    have h1 : ((na0 0 + na0 1 + na0 2 : ℕ) : ℝ) * (Real.pi / n0) = (n0 : ℝ) * (Real.pi / n0) := by
      have hn0R : (0 : ℝ) < n0 := by exact_mod_cast hn0pos
      push_cast
      have e0 := hmna 0; have e1 := hmna 1; have e2 := hmna 2
      calc ((na0 0 : ℝ) + na0 1 + na0 2) * (Real.pi / n0) = m 0 + m 1 + m 2 := by
            rw [e0, e1, e2]; ring
        _ = Real.pi := hsum
        _ = (n0 : ℝ) * (Real.pi / n0) := by field_simp
    have h2 := mul_right_cancel₀ (by positivity : Real.pi / (n0 : ℝ) ≠ 0) h1
    exact_mod_cast h2
  set g := Nat.gcd (na0 0) (Nat.gcd (na0 1) (na0 2)) with hg
  have hna0pos : 0 < na0 0 := by
    rcases Nat.eq_zero_or_pos (na0 0) with h | h
    · exfalso
      have := hpos 0
      rw [hmna 0, h] at this
      simp at this
    · exact h
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hna0pos
  have hg0 : g ∣ na0 0 := Nat.gcd_dvd_left _ _
  have hg1 : g ∣ na0 1 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hg2 : g ∣ na0 2 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hgn : g ∣ n0 := hsum0 ▸ dvd_add (dvd_add hg0 hg1) hg2
  obtain ⟨n1, hn1⟩ := hgn
  obtain ⟨a0, ha0⟩ := hg0
  obtain ⟨a1, ha1⟩ := hg1
  obtain ⟨a2, ha2⟩ := hg2
  refine ⟨n1, ![a0, a1, a2], ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n1 with h | h
    · rw [h] at hn1; omega
    · exact h
  · have hn1pos : (0 : ℝ) < n1 := by
      have : 0 < n1 := by
        rcases Nat.eq_zero_or_pos n1 with h | h
        · rw [h] at hn1; omega
        · exact h
      exact_mod_cast this
    have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
    have e0 : m 0 = (a0 : ℝ) * Real.pi / n1 := by rw [hmna 0, ha0, hn1]; push_cast; field_simp
    have e1 : m 1 = (a1 : ℝ) * Real.pi / n1 := by rw [hmna 1, ha1, hn1]; push_cast; field_simp
    have e2 : m 2 = (a2 : ℝ) * Real.pi / n1 := by rw [hmna 2, ha2, hn1]; push_cast; field_simp
    intro l
    fin_cases l
    · simpa using e0
    · simpa using e1
    · simpa using e2
  · have h1 : g = g * Nat.gcd a0 (Nat.gcd a1 a2) := by
      calc g = Nat.gcd (na0 0) (Nat.gcd (na0 1) (na0 2)) := rfl
        _ = Nat.gcd (g * a0) (Nat.gcd (g * a1) (g * a2)) := by rw [ha0, ha1, ha2]
        _ = g * Nat.gcd a0 (Nat.gcd a1 a2) := by rw [Nat.gcd_mul_left g a1 a2, Nat.gcd_mul_left]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    exact Nat.eq_of_mul_eq_mul_left hgpos (h1.symm.trans (mul_one g).symm)

end Erdos634.Draft.LaczFormal.T51i1

#print axioms Erdos634.Draft.LaczFormal.T51i1.stile_identity_vtx
#print axioms Erdos634.Draft.LaczFormal.T51i1.exists_den
