-- Draft/LaczFormalDM140T51i10.lean -- Laczkovich (Discrete Math. 140 (1995)) THEOREM 5.1 (similar pieces, rational angles) AS PRINTED, assembly.
--   `main_normP` (normalised target) and `thm51_similar`: for any dissection `D : SimRD N` of a triangle `T` whose pieces have rational angles, `Out51` holds for the model
--   angles in a suitable order and the target angles in some order: the printed cases (i) tile, (ii) gamma = pi/2 & (alpha,alpha,2beta), (iii) T equilateral (+ the printed
--   triples when the corner count is not (3,0)), (iv) (pi/6,pi/6,2pi/3) -> (pi/6,pi/3,pi/2), (v), (vi), (vii) the three triples, T the isosceles right triangle.
--   RESIDUAL (named): in case (iii) the printed list of four triples is proved only for the pieces whose count is not (p,q)=(3,0); for (3,0) (a/n = 1/3, T equilateral) the
--   statement here is `alpha = pi/3 & T equilateral` (this is the case (4) a/n = 1/3 of the print, p. 91-92, NOT formalized).  Nothing else is assumed.
--   STATUS (header refreshed 2026-10-24, comment-only): the RESIDUAL above is CLOSED in later files: the (3,0) case is `T51m.thm51_case_iii_exact` (T51m1/m2) via `T51k.adm_survivors`; the exact
--   printed statement is `T51p.thm51_similar_printed` (T51p0) / `T51n.thm51_similar_exact`.  `thm51_similar` here keeps the WEAKER clause (iii) (bare alpha = pi/3) in `Out51`; cite `_printed`, not this theorem, as Thm 5.1.
--   HAZARD (comment-only, 2026-10-24; audit laczkovich_A3G_batch3/batch4 VERDICT.md): `thm51_similar` is the WEAKER HISTORICAL form (clause (iii) bare alpha = pi/3), still exported and still used inside
--   `T51i13.shape_cases` (harmless there: clause (iii) is eliminated by non-equilateral T). The EXACT printed statement is `T51p.thm51_similar_printed` (conclusion `Out51p`). Internal audit SOUND WITH GAPS (not VERIFIED; no outside check).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1, Combinatorica 10 (1990) Thm 23), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i8

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal4 (T3 Out sum3 exists_perm3)
open Erdos634.Draft.LaczFormal4.T51d (Out51)
open Erdos634.Draft.LaczFormal.T51i4 (Case7 third_ne)
open Erdos634.Laczkovich.L23V (T4pi)

namespace Erdos634.Draft.LaczFormal.T51i10

variable {N : ℕ}

theorem main_normP (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles D.model))
    (hrat : ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi) :
    ∃ σ ρ : Equiv.Perm (Fin 3), Out51 (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) := by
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
  have key := Erdos634.Draft.LaczFormal4.T51d.thm51_modulo_conjP Rz (fun l => D.model.angleAt l) (fun i => T.angleAt (ρ i)) c
    hpos hsum hT hAp hAs hvc' n hn na hna hmin
    (fun a b ℓ hab hal hbl hz => Erdos634.Draft.LaczFormal.T51i2.conjTile_geo D hN T hreg hbase hup hTF hn na hlt haA idx hidxA c ρ hc
      a b ℓ hab hal hbl hz Rz (fun x hx => hx))
    (fun a b ℓ hab hal hbl hz hres => Erdos634.Draft.LaczFormal.T51i3.hkill_geo D hN T hreg hbase hup hTF hn na hna'
      (fun i => T.angleAt (ρ i)) ρ (fun i => rfl) hAs c a b ℓ hab hal hbl
      (fun i => by
        show T.angleAt (ρ i) = _
        rw [hT i, sum3 (fun l => (c i l : ℝ) * D.model.angleAt l) a b ℓ hab hal hbl, hz i]; simp) hres)
  rcases key with ⟨σ, hσ⟩ | ⟨a, b, ℓ, hab, hal, hbl, hma, -, -, hT3⟩
  · exact ⟨σ, ρ, hσ⟩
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
      refine ⟨σ, ρ, ?_⟩
      show Out51 (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2)) _ _ _
      rw [e0, e1, e2, hma, hmx, hl0]
      exact Or.inl hT3'
    · have hv : ∃ i, D.model.angleAt (σ i) = Real.pi / 4 := ⟨σ.symm a, by simpa using hma⟩
      refine ⟨σ, ρ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hT3'⟩)))))⟩
      rcases h4 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact Or.inr (Or.inr ⟨h0, h1, h2⟩)
      · exact Or.inl ⟨h0, h1, h2⟩
      · exfalso
        obtain ⟨i, hi⟩ := hv
        fin_cases i <;> simp at hi <;> linarith
      · exact Or.inr (Or.inl ⟨h0, h1, h2⟩)

theorem thm51_similar (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hrat : ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi) :
    ∃ σ ρ : Equiv.Perm (Fin 3), Out51 (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) := by
  obtain ⟨D', T', hreg', hmodel, hang, hbase, hup, hTF⟩ := Erdos634.Draft.LaczFormal.T51h3.normalize D T hreg
  have := main_normP D' T' hreg' hbase hup hTF (by simpa only [hmodel] using hrat)
  simp only [hmodel, hang] at this
  exact this

end Erdos634.Draft.LaczFormal.T51i10

#print axioms Erdos634.Draft.LaczFormal.T51i10.thm51_similar
