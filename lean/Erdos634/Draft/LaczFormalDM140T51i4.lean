-- Draft/LaczFormalDM140T51i4.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1 for SIMILAR pieces (rational angles), wiring part 4: the assembly.
--   `main_norm`: for a normalised `SimRD` of a triangle with rational model angles, the conclusion of `thm51_modulo_conj` is obtained with NO hypothesis left:
--     * the least common denominator `n`, `na` (`exists_den`);  * the conjugate data `ConjTile` (`conjTile_geo`);  * the residue tiles (`hkill_geo`);
--     * case (vii) / E1 via `thm23_of_right_triangle` (Laczkovich Thm 23 for the doubled rectangle), the printed triples `Case7`.
--   `thm51_similar_out`: any `SimRD` of a triangle (normalisation by `T51h3.normalize`), rational or not (irrational: `thm41_sim`): `Out` (cases (i)-(vi) in the form
--   of Thm 4.1) or `Case7` (target = isosceles right triangle).  This is Thm 4.1 + Thm 5.1 in the shared output format `Out`; the printed 5.1 refinement is a separate step.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1, Combinatorica 10 (1990) Thm 23), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i3
import Erdos634.Draft.LaczFormalDM140T51h5
import Erdos634.Draft.LaczFormal4e

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal4 (T3 Out sum3 exists_perm3)
open Erdos634.Laczkovich.L23V (T4pi)

namespace Erdos634.Draft.LaczFormal.T51i4

variable {N : ℕ}

/-- The three triples of the printed case (vii) (for the tile angles in a suitable order). -/
def Case7 (α β γ : ℝ) : Prop :=
  (α = Real.pi / 8 ∧ β = Real.pi / 4 ∧ γ = 5 * Real.pi / 8) ∨ (α = Real.pi / 4 ∧ β = Real.pi / 3 ∧ γ = 5 * Real.pi / 12) ∨
  (α = Real.pi / 12 ∧ β = Real.pi / 4 ∧ γ = 2 * Real.pi / 3)

theorem third_ne : ∀ a l : Fin 3, a ≠ l → ∃ x, x ≠ a ∧ x ≠ l := by decide

theorem main_norm (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles D.model))
    (hrat : ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi) :
    (∃ σ ρ : Equiv.Perm (Fin 3), Out (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2))) ∨
    (∃ σ ρ : Equiv.Perm (Fin 3), Case7 (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2)) ∧
      T3 (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2)) := by
  have hpi := Real.pi_pos
  have hN := Erdos634.Draft.LaczFormal.T51h3.pos_of_region D T hreg
  obtain ⟨c, ρ, idx, hidxA, hc, hT, hvc⟩ := Erdos634.Draft.LaczFormal.T51i1.stile_identity_vtx D T hreg
  have hpos : ∀ l, 0 < D.model.angleAt l := fun l => Erdos634.MarchFlank.cornerAngle_pos D.model l
  have hsum : D.model.angleAt 0 + D.model.angleAt 1 + D.model.angleAt 2 = Real.pi :=
    Erdos634.Draft.LaczFormal.angleAt_sum D.model
  have hAp : ∀ i, 0 < T.angleAt (ρ i) := fun i => Erdos634.MarchFlank.cornerAngle_pos T (ρ i)
  have hAs : T.angleAt (ρ 0) + T.angleAt (ρ 1) + T.angleAt (ρ 2) = Real.pi := by
    have := Equiv.sum_comp ρ (fun k => T.angleAt k)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [Erdos634.Draft.LaczFormal.angleAt_sum T]
  obtain ⟨n, na, hn, hna, hmin⟩ := Erdos634.Draft.LaczFormal.T51i1.exists_den (fun l => D.model.angleAt l) hrat hpos hsum
  have hna' : ∀ l, D.model.angleAt l = na l * Real.pi / n := hna
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hna_pos : ∀ l, 0 < na l := fun l => by
    rcases Nat.eq_zero_or_pos (na l) with h | h
    · exfalso; have := hpos l; rw [hna' l, h] at this; simp at this
    · exact h
  have hsumna : na 0 + na 1 + na 2 = n := by
    have h1 : ((na 0 + na 1 + na 2 : ℕ) : ℝ) * (Real.pi / n) = ((1 : ℕ) : ℝ) * Real.pi := by
      push_cast
      calc ((na 0 : ℝ) + na 1 + na 2) * (Real.pi / n)
          = D.model.angleAt 0 + D.model.angleAt 1 + D.model.angleAt 2 := by
            rw [hna' 0, hna' 1, hna' 2]; ring
        _ = Real.pi := hsum
        _ = 1 * Real.pi := (one_mul _).symm
    have := Erdos634.Draft.LaczFormal4.T51d.nat_eq_of_real hn h1
    omega
  have hlt : ∀ l, 0 < na l ∧ na l < n := fun l => by
    have := hna_pos 0; have := hna_pos 1; have := hna_pos 2
    refine ⟨hna_pos l, ?_⟩
    fin_cases l <;> simp <;> omega
  have haA : ∀ l, D.model.angleAt l = Real.pi * na l / n := fun l => by rw [hna' l]; ring
  let Rz : (Fin 3 → ℕ) → Prop := fun x => ∃ X, (∃ j k, (D.tile j).pts k = X) ∧ (∀ j, X ≠ T.pts j) ∧ ∀ l, x l = scnt D idx X l
  have hvc' : ∀ l l' : Fin 3, ∑ i, c i l' < ∑ i, c i l →
      ∃ (x : Fin 3 → ℕ) (v : ℕ), (v = 1 ∨ v = 2) ∧ x l < x l' ∧ ∑ k, (x k : ℝ) * D.model.angleAt k = v * Real.pi ∧ Rz x := by
    intro l l' h
    obtain ⟨X, v, hv, hX1, hX2, hlt', hsm⟩ := hvc l l' h
    exact ⟨fun k => scnt D idx X k, v, hv, hlt', hsm, X, hX1, hX2, fun l => rfl⟩
  have key := Erdos634.Draft.LaczFormal4.T51d.thm51_modulo_conj Rz (fun l => D.model.angleAt l) (fun i => T.angleAt (ρ i)) c
    hpos hsum hT hAp hAs hvc' n hn na hna hmin
    (fun a b ℓ hab hal hbl hz => Erdos634.Draft.LaczFormal.T51i2.conjTile_geo D hN T hreg hbase hup hTF hn na hlt haA idx hidxA c ρ hc
      a b ℓ hab hal hbl hz Rz (fun x hx => hx))
    (fun a b ℓ hab hal hbl hz hres => Erdos634.Draft.LaczFormal.T51i3.hkill_geo D hN T hreg hbase hup hTF hn na hna'
      (fun i => T.angleAt (ρ i)) ρ (fun i => rfl) hAs c a b ℓ hab hal hbl
      (fun i => by
        show T.angleAt (ρ i) = _
        rw [hT i, sum3 (fun l => (c i l : ℝ) * D.model.angleAt l) a b ℓ hab hal hbl, hz i]; simp) hres)
  rcases key with ⟨σ, hσ⟩ | ⟨a, b, ℓ, hab, hal, hbl, hma, -, -, hT3⟩
  · exact Or.inl ⟨σ, ρ, hσ⟩
  · -- E1: T is the isosceles right triangle
    have hT3' : T3 (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) := hT3
    have hk : ∃ k, T.angleAt k = Real.pi / 2 := by
      rcases hT3' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨ρ 2, h2⟩
      · exact ⟨ρ 1, h1⟩
      · exact ⟨ρ 2, h2⟩
      · exact ⟨ρ 1, h1⟩
      · exact ⟨ρ 0, h0⟩
      · exact ⟨ρ 0, h0⟩
    obtain ⟨k, hk⟩ := hk
    have hma : D.model.angleAt a = Real.pi / 4 := hma
    rcases Erdos634.Draft.LaczFormal.T51h5.thm23_of_right_triangle D T hreg k hk with ⟨l0, hl0⟩ | ⟨σ, h4⟩
    · have hal0 : a ≠ l0 := by
        intro h; rw [h, hl0] at hma; linarith
      obtain ⟨x, hxa, hxl⟩ := third_ne a l0 hal0
      obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a x l0 (Ne.symm hxa) hal0 hxl
      have hs3 := sum3 (fun l => D.model.angleAt l) a x l0 (Ne.symm hxa) hal0 hxl
      rw [Fin.sum_univ_three] at hs3
      have hmx : D.model.angleAt x = Real.pi / 4 := by linarith
      refine Or.inl ⟨σ, ρ, ?_⟩
      show Out (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2)) _ _ _
      rw [e0, e1, e2, hma, hmx, hl0]
      exact Or.inl hT3'
    · have hv : ∃ i, D.model.angleAt (σ i) = Real.pi / 4 := ⟨σ.symm a, by simpa using hma⟩
      refine Or.inr ⟨σ, ρ, ?_, hT3'⟩
      rcases h4 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact Or.inr (Or.inr ⟨h0, h1, h2⟩)
      · exact Or.inl ⟨h0, h1, h2⟩
      · exfalso
        obtain ⟨i, hi⟩ := hv
        fin_cases i <;> simp at hi <;> linarith
      · exact Or.inr (Or.inl ⟨h0, h1, h2⟩)

theorem thm51_similar_out (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) :
    (∃ σ ρ : Equiv.Perm (Fin 3), Out (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2))) ∨
    (∃ σ ρ : Equiv.Perm (Fin 3), Case7 (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2)) ∧
      T3 (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2)) := by
  by_cases hrat : ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi
  · obtain ⟨D', T', hreg', hmodel, hang, hbase, hup, hTF⟩ := Erdos634.Draft.LaczFormal.T51h3.normalize D T hreg
    have := main_norm D' T' hreg' hbase hup hTF (by simpa only [hmodel] using hrat)
    simp only [hmodel, hang] at this
    exact this
  · exact Or.inl (Erdos634.Draft.LaczFormal4.thm41_sim D T hreg hrat)

end Erdos634.Draft.LaczFormal.T51i4

#print axioms Erdos634.Draft.LaczFormal.T51i4.main_norm
#print axioms Erdos634.Draft.LaczFormal.T51i4.thm51_similar_out
