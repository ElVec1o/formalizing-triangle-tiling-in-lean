import Erdos634.Draft.BeesonRF22G
import Erdos634.Draft.BeesonIso5f

/-!
# Beeson, "Tilings of an isosceles triangle" (arXiv 1206.1974 v7), Lemma 11.9 for the isosceles triangle (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.9, 11.2, 10.1, Thm 10.7; arXiv 1206.2229), Rosu, Zhang, Laczkovich (DCG 48 (2012), Sect. 4), Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`beeson_l11_9`: isosceles `ABC` (base angles `alpha` at corners 0, 1), `N`-tiled by the tile `(alpha, beta, 2 alpha)` (`TwoAlphaData`), H1.  In the counterclockwise polygon form `P`, `j` the base side (`AC`),
for every walk `L1 ++ e :: L2` of tiles along the base: if `L1 <> []` (the tile `T` of the step `e` has no vertex at the corner `v_j`) then its third vertex `R` is not on the leg through `v_j`
(`R` on the segment `v_{j-1} v_j`, `R <> v_j`); if `L2 <> []` (no vertex at `v_{j+1}`) then `R` is not on the leg through `v_{j+1}`.  This is Lemma 11.9 of the print
(a tile supported by `AC` with no vertex at `A` or `C` has no vertex on `AB`, `BC`), with a repaired proof: the printed proof is not formalized; see `BeesonRF22A` and internal working notes.
`R <> X0, X1` is the statement that `R` is the third vertex (not an end of the base edge).
Witness: `wit_1125_hyps` (BeesonIso4e) (the hypotheses on `D` are those of `beeson_l11_10`); `BeesonRF22I.wit_arith` (the arithmetic core on the tile `(4,5,6)`) and `BeesonRF22I.beeson_l11_9_hyps_sat`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N : ℕ}

theorem beeson_l11_9 (D : CongruentDissection N) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : D.model.TwoAlphaData α a b c) (hA : D.target.angleAt 0 = α) (hB : D.target.angleAt 1 = α) :
    ∃ (P : ConvPoly 3) (j : Fin 3), P.carrier = D.target.carrier ∧
      (P.v j = D.target.pts 0 ∧ P.v (j + 1) = D.target.pts 1 ∨ P.v j = D.target.pts 1 ∧ P.v (j + 1) = D.target.pts 0) ∧
      ∀ (L1 L2 : List (Fin N × Plane × Plane)) (e : Fin N × Plane × Plane),
        WalkT D.toRegion.toRegionDissection (toV2 (P.e j)) (P.v j) (P.v (j + 1)) (L1 ++ e :: L2) →
        (L1 ≠ [] → ∀ (R : Plane) (lam : ℝ) (gR : Fin 3), lam < 1 → R = (1 - lam) • P.v (j - 1) + lam • P.v j →
          (D.toRegion.tile e.1).pts gR = R → R ≠ e.2.1 → R ≠ e.2.2 → False) ∧
        (L2 ≠ [] → ∀ (R : Plane) (lam : ℝ) (gR : Fin 3), lam < 1 → R = (1 - lam) • P.v (j + 1 + 1) + lam • P.v (j + 1) →
          (D.toRegion.tile e.1).pts gR = R → R ≠ e.2.1 → R ≠ e.2.2 → False) := by
  have hrel0 := (Erdos634.Draft.BeesonIsoL11Geo.l11_1_4 D hα h hA hB).1
  obtain ⟨κ, -, -, -, -, hc2, -, hY2, hX1e⟩ := Row4.sides D h hA hB
  have h' := h
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  set C := relabel D.toRegion σ with hC
  have hAC : C.model.angleAt 0 = α := (relabel_angleAt D.toRegion σ 0).trans h0
  have hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0 := by
    rw [hAC]; exact (relabel_angleAt D.toRegion σ 1).trans h1
  have hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0 := by
    rw [hAC]; exact (relabel_angleAt D.toRegion σ 2).trans h2
  have hirr : ¬ ∃ r : ℚ, C.model.angleAt 0 = (r : ℝ) * Real.pi := by rw [hAC]; exact hα
  obtain ⟨P, hPc, τ, hPa, hPv⟩ := exists_convpoly_of_tri' D.target
  have hreg : C.region = P.carrier := hPc.symm
  haveI : HasFansC C.toRegionDissection := hasFansC_poly _ P hreg
  obtain ⟨idx, hidx, hidxA⟩ := exists_idx_both C
  have ea : slen C 0 = a := (relabel_slen D.toRegion σ 0).trans o0
  have eb : slen C 1 = b := (relabel_slen D.toRegion σ 1).trans o1
  have ec : slen C 2 = c := (relabel_slen D.toRegion σ 2).trans o2
  have hrel : slen C 2 ^ 2 = slen C 0 ^ 2 + slen C 0 * slen C 1 := by rw [ea, eb, ec]; exact hrel0
  have htri : slen C 1 < slen C 0 + slen C 2 := by
    have := Tri.oppLen_lt_sum C.model 1
    have e0 : C.model.oppLen 0 = slen C 0 := rfl
    have e1 : C.model.oppLen 1 = slen C 1 := rfl
    have e2 : C.model.oppLen 2 = slen C 2 := rfl
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at this
    rw [e0, e1, e2] at this
    linarith
  have hsum := Erdos634.Draft.LaczFormal.angleAt_sum D.target
  have t2 : D.target.angleAt 2 = Real.pi - 2 * α := by linarith
  have hang : ∀ j : Fin 3, D.target.angleAt j = α ∨ D.target.angleAt j = Real.pi - 2 * α := by
    intro j; fin_cases j
    · exact Or.inl hA
    · exact Or.inl hB
    · exact Or.inr t2
  obtain ⟨k0, hk0⟩ := τ.surjective 2
  obtain ⟨kA, hkA⟩ := τ.surjective 0
  obtain ⟨r, s, hr, hs⟩ := beeson_thm107_proved C P hreg hβ hγ hirr
    (fun k => by rw [hPa, hAC]; exact hang _) (k0 - 1) (by simp only [sub_add_cancel]; rw [hPa, hk0, hAC]; exact t2)
    (kA - 1) (by simp only [sub_add_cancel]; rw [hPa, hkA, hAC]; exact hA)
  have ha0 : 0 < a := ea ▸ slen_pos C 0
  have hb0 : 0 < b := eb ▸ slen_pos C 1
  have hc0 : 0 < c := ec ▸ slen_pos C 2
  have hrat1 : a = (r : ℝ) * b := by rw [← ea, ← eb]; exact hr
  have hrat2 : c = (s : ℝ) * a := by rw [← ea, ← ec]; exact hs
  have htri' : b < a + c := by rw [← ea, ← eb, ← ec]; exact htri
  obtain ⟨t, ht, kt, mt, hcop, hlt, hm2, pa, pb, pc⟩ := Erdos634.Draft.BeesonIso3a.tile_param ha0 hb0 hc0 hrel0 htri' hrat1 hrat2
  have ea' : slen C 0 = t * (kt : ℝ) ^ 2 := by rw [ea]; exact pa
  have eb' : slen C 1 = t * ((mt : ℝ) ^ 2 - (kt : ℝ) ^ 2) := by rw [eb]; exact pb
  have ec' : slen C 2 = t * ((kt : ℝ) * mt) := by rw [ec]; exact pc
  obtain ⟨hab, hac, hbc⟩ := param_distinct ht hcop hlt hm2 ea' eb' ec'
  have hPang : ∀ k : Fin 3, P.angle (k + 1) = C.model.angleAt 0 ∨ P.angle (k + 1) = Real.pi - 2 * C.model.angleAt 0 :=
    fun k => by rw [hPa, hAC]; exact hang _
  -- distances in the triangle
  have dBase : dist (D.target.pts 0) (D.target.pts 1) = D.target.oppLen 2 := rfl
  have dLeg1 : dist (D.target.pts 1) (D.target.pts 2) = D.target.oppLen 0 := rfl
  have dLeg2 : dist (D.target.pts 2) (D.target.pts 0) = D.target.oppLen 1 := rfl
  have hca : slen C 2 * D.target.oppLen 0 = slen C 0 * D.target.oppLen 2 := by
    rw [ea, ec, hY2, hc2]; ring
  -- the position of the base
  have hPu : P.v (τ.symm 0) = D.target.pts 0 := by rw [hPv]; simp
  have hPw : P.v (τ.symm 1) = D.target.pts 1 := by rw [hPv]; simp
  have hPb : P.v (τ.symm 2) = D.target.pts 2 := by rw [hPv]; simp
  have hAu : P.angle (τ.symm 0) = α := by rw [hPa]; simp; exact hA
  have hAw : P.angle (τ.symm 1) = α := by rw [hPa]; simp; exact hB
  have hAb : P.angle (τ.symm 2) = Real.pi - 2 * α := by rw [hPa]; simp; exact t2
  have hu : τ.symm 0 ≠ τ.symm 1 := fun e => by have := τ.symm.injective e; simp at this
  have h3 : ∀ x y : Fin 3, x ≠ y → y = x + 1 ∨ x = y + 1 := by
    intro x y; fin_cases x <;> fin_cases y <;> simp
  have hz1 : τ.symm 2 ≠ τ.symm 0 := fun e => by have := τ.symm.injective e; simp at this
  have hz2 : τ.symm 2 ≠ τ.symm 1 := fun e => by have := τ.symm.injective e; simp at this
  have h4 : ∀ k z : Fin 3, z ≠ k + 1 → z ≠ k + 1 + 1 → z = k + 1 + 1 + 1 := by
    intro k z; fin_cases k <;> fin_cases z <;> simp

  have core : ∀ k : Fin 3, ((τ.symm 0 = k + 1 ∧ τ.symm 1 = k + 1 + 1) ∨ (τ.symm 1 = k + 1 ∧ τ.symm 0 = k + 1 + 1)) → τ.symm 2 = k + 1 + 1 + 1 →
      ∀ (L1 L2 : List (Fin N × Plane × Plane)) (e : Fin N × Plane × Plane),
        WalkT D.toRegion.toRegionDissection (toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) (L1 ++ e :: L2) →
        (L1 ≠ [] → ∀ (R : Plane) (lam : ℝ) (gR : Fin 3), lam < 1 → R = (1 - lam) • P.v k + lam • P.v (k + 1) →
          (D.toRegion.tile e.1).pts gR = R → R ≠ e.2.1 → R ≠ e.2.2 → False) ∧
        (L2 ≠ [] → ∀ (R : Plane) (lam : ℝ) (gR : Fin 3), lam < 1 → R = (1 - lam) • P.v (k + 1 + 1 + 1) + lam • P.v (k + 1 + 1) →
          (D.toRegion.tile e.1).pts gR = R → R ≠ e.2.1 → R ≠ e.2.2 → False) := by
    intro k hk hk2 L1 L2 e W
    have hxx : P.angle (k + 1) = C.model.angleAt 0 ∧ P.angle (k + 1 + 1) = C.model.angleAt 0 := by
      rcases hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨by rw [hAC, ← e1]; exact hAu, by rw [hAC, ← e2]; exact hAw⟩
      · exact ⟨by rw [hAC, ← e1]; exact hAw, by rw [hAC, ← e2]; exact hAu⟩
    exact ⟨fun hL1 R lam gR hl hR hRt hX0 hX1 => l11_9_poly C P hreg idx hidx hidxA hβ hγ hirr hab hac hbc ht hcop hlt hm2 ea' eb' ec' k hxx.1 W hL1 hl hR hRt hX0 hX1,
      fun hL2 R lam gR hl hR hRt hX0 hX1 => l11_9_poly_C C P hreg idx hidx hidxA hβ hγ hirr hab hac hbc ht hcop hlt hm2 ea' eb' ec' k hxx.2 W hL2 hl hR hRt hX0 hX1⟩
  rcases h3 _ _ hu with hc | hc
  · obtain ⟨k, hk⟩ : ∃ k, k + 1 = τ.symm 0 := ⟨τ.symm 0 - 1, sub_add_cancel _ _⟩
    have e1 : τ.symm 0 = k + 1 := hk.symm
    have e2 : τ.symm 1 = k + 1 + 1 := by rw [hc, e1]
    have e3 : τ.symm 2 = k + 1 + 1 + 1 := h4 k _ (by rw [← e1]; exact hz1) (by rw [← e2]; exact hz2)
    refine ⟨P, k + 1, hPc, Or.inl ⟨by rw [← e1]; exact hPu, by rw [← e2]; exact hPw⟩, ?_⟩
    intro L1 L2 e W
    obtain ⟨c1, c2⟩ := core k (Or.inl ⟨e1, e2⟩) e3 L1 L2 e W
    exact ⟨fun hL1 R lam gR hl hR => c1 hL1 R lam gR hl (by simpa using hR), c2⟩
  · obtain ⟨k, hk⟩ : ∃ k, k + 1 = τ.symm 1 := ⟨τ.symm 1 - 1, sub_add_cancel _ _⟩
    have e1 : τ.symm 1 = k + 1 := hk.symm
    have e2 : τ.symm 0 = k + 1 + 1 := by rw [hc, e1]
    have e3 : τ.symm 2 = k + 1 + 1 + 1 := h4 k _ (by rw [← e1]; exact hz2) (by rw [← e2]; exact hz1)
    refine ⟨P, k + 1, hPc, Or.inr ⟨by rw [← e1]; exact hPw, by rw [← e2]; exact hPu⟩, ?_⟩
    intro L1 L2 e W
    obtain ⟨c1, c2⟩ := core k (Or.inr ⟨e1, e2⟩) e3 L1 L2 e W
    exact ⟨fun hL1 R lam gR hl hR => c1 hL1 R lam gR hl (by simpa using hR), c2⟩


end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.beeson_l11_9
