import Erdos634.Draft.L95CRatTile
import Erdos634.MarchFlank

/-!
# L95C RatMain: Lemma 2.2(ii) for a rational tile, all angles, as a rational similar dissection (Lemma 2.2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
The strip induction of `L95CStrips` re-run for the glue predicate `RatSimDiss R.Δ` (`strips_ind_gen`), with the rational base case `RatPar.base`.
For a rational tile `R` with angles `alpha, beta` at its vertices 0, 1, and rational `p = AB`, `q = BC` with `DC > 0` (`q sin(alpha+2beta) < p sin beta`), the real-angle trapezoid of `lemma22ii_strips_all_angles`
is a `RatSimDiss`: every piece is a tile with rational sides.
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.CertCoord Erdos634.L95C.L22 Erdos634.L95C.Gen Erdos634.L95C Erdos634.LaczL35 Real

theorem TileData.ca_q {R : RTri} {sa ca sb cb : ℝ} (hd : TileData R sa ca sb cb) : IsQ ca := by
  rw [hd.hca]; exact ⟨((R.b : ℚ) ^ 2 + R.c ^ 2 - R.a ^ 2) / (2 * R.b * R.c), by push_cast; ring⟩
theorem TileData.cb_q {R : RTri} {sa ca sb cb : ℝ} (hd : TileData R sa ca sb cb) : IsQ cb := by
  rw [hd.hcb]; exact ⟨((R.a : ℚ) ^ 2 + R.c ^ 2 - R.b ^ 2) / (2 * R.a * R.c), by push_cast; ring⟩

theorem strip_base_rat {R : RTri} {P0 : Par} (hd : TileData R P0.sa P0.ca P0.sb P0.cb) (δ : ℝ) (hδ : 0 < δ) (hδQ : IsQ δ)
    (m : ℝ) (hm : 0 < m) (hmQ : IsQ m) (hw : δ * P0.sb ^ 2 < m - (c1of P0 δ + dxof P0 δ)) :
    RatSimDiss R.Δ (T (c1of P0 δ) (dxof P0 δ) (hof P0 δ) m 1) := by
  have hsb := P0.hsb; have hsa := P0.hsa
  have hp : 0 < m / (P0.sa * P0.sb) := by positivity
  have hpm : m / (P0.sa * P0.sb) * P0.sa * P0.sb = m := by field_simp
  have hfx : 0 < m / (P0.sa * P0.sb) * P0.sa * P0.sb - 2 * P0.ca * P0.cb * δ * P0.sa * P0.sb + 2 * δ * P0.sa ^ 2 * P0.sb ^ 2
      - δ * P0.sa ^ 2 - δ * P0.sb ^ 2 := by
    rw [fx_real P0.sa P0.ca P0.sb P0.cb _ δ P0.hB, hpm]
    unfold c1of dxof Par.sg at hw
    linarith
  let P : Par := { P0 with p := m / (P0.sa * P0.sb), q := δ, hp := hp, hq := hδ, hfx := hfx }
  have hR : RatPar R P := RatPar.of_data hd (hmQ.div hd.hsasb) hδQ
  have := hR.base
  have hK := K_eq P
  have e1 : c1of P P.q = c1of P0 δ := rfl
  have e2 : dxof P P.q = dxof P0 δ := rfl
  have e3 : hof P P.q = hof P0 δ := rfl
  have e4 : P.p * P.sa * P.sb = m := hpm
  rw [e1, e2, e3, e4] at hK
  rw [hK] at this
  exact this

theorem c1dx_q {R : RTri} {P0 : Par} (hd : TileData R P0.sa P0.ca P0.sb P0.cb) (δ : ℝ) (hδQ : IsQ δ) :
    IsQ (c1of P0 δ + dxof P0 δ) := by
  unfold c1of dxof Par.sg
  have e : P0.sa * P0.sb * δ * (P0.ca * P0.cb - P0.sa * P0.sb) + P0.sa * δ * (P0.sa * P0.cb + P0.ca * P0.sb) * P0.cb
      = (P0.sa * P0.sb) * δ * (P0.ca * P0.cb - P0.sa * P0.sb) + δ * P0.cb * ((P0.sa ^ 2) * P0.cb + P0.ca * (P0.sa * P0.sb)) := by ring
  rw [e]
  have hca := hd.ca_q
  have hcb := hd.cb_q
  exact ((hd.hsasb.mul hδQ).mul ((hca.mul hcb).sub hd.hsasb)).add ((hδQ.mul hcb).mul ((hd.hsa2.mul hcb).add (hca.mul hd.hsasb)))

theorem lemma22ii_rat_aux (R : RTri) (α β p q : ℝ) (hαd : α = vang R.Δ 0) (hβd : β = vang R.Δ 1)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < π) (hp : 0 < p) (hq : 0 < q) (hpQ : IsQ p) (hqQ : IsQ q)
    (hDC : q * sin (α + 2 * β) < p * sin β) :
    RatSimDiss R.Δ (QuadSet (0, 0) (p * sin α * sin β, 0)
        (p * sin α * sin β - q * (sin α * sin β * cos (α + β)), q * (sin α * sin β * sin (α + β)))
        (sin α * q * sin (α + β) * cos β, q * (sin α * sin β * sin (α + β)))) := by
  have hsa : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsb : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hsg : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi (by linarith) hαβ
  have hd0 : TileData R (sin α) (cos α) (sin β) (cos β) := by rw [hαd, hβd]; exact tileData R trivial
  obtain ⟨P0, h1, h2, h3, h4, -, -⟩ := exists_par α β (sin β / sin α + |sin (α + 2 * β)| / sin β + 1) 1 hα hβ hαβ
    (by positivity) one_pos (by
      have h5 : sin (α + 2 * β) / sin β ≤ |sin (α + 2 * β)| / sin β :=
        div_le_div_of_nonneg_right (le_abs_self _) hsb.le
      have h6 : 1 * sin β / sin α = sin β / sin α := by ring
      rw [h6]
      have : 1 * sin (α + 2 * β) / sin β = sin (α + 2 * β) / sin β := by ring
      rw [this]
      linarith)
  have hsg0 : P0.sg = sin (α + β) := by rw [Par.sg, h1, h2, h3, h4, sin_add]
  have hcab : P0.ca * P0.cb - P0.sa * P0.sb = cos (α + β) := by rw [h2, h4, h1, h3, cos_add]
  have hs3 : sin (α + 2 * β) = sin (α + β) * cos β + cos (α + β) * sin β := by
    rw [show α + 2 * β = (α + β) + β by ring, sin_add]
  set m : ℝ := p * sin α * sin β with hm
  set κ : ℝ := sin α * sin (α + 2 * β) with hκ
  have hmpos : 0 < m := by positivity
  have hwpos : 0 < m - q * κ := by
    have : m - q * κ = sin α * (p * sin β - q * sin (α + 2 * β)) := by rw [hm, hκ]; ring
    rw [this]; exact mul_pos hsa (by linarith)
  set μ : ℝ := min m (m - q * κ) with hμ
  have hμpos : 0 < μ := lt_min hmpos hwpos
  obtain ⟨n, hn⟩ := exists_nat_gt (q * sin β ^ 2 / μ)
  have hnpos : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos
  set δ : ℝ := q / n with hδ
  have hδpos : 0 < δ := by positivity
  have hcd : c1of P0 δ + dxof P0 δ = δ * κ := by
    unfold c1of dxof
    rw [hsg0, hcab, hκ, hs3, h1, h3, h4]
    ring
  have hHyp : Hyp P0 δ n m := by
    refine ⟨hmpos, fun j hj1 hjn => ?_⟩
    rw [hcd, h3]
    have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hlow : μ ≤ m - j * (δ * κ) := by
      have hjδ : (j : ℝ) * δ ≤ q := by
        have : (j : ℝ) * (q / n) ≤ n * (q / n) := by
          apply mul_le_mul_of_nonneg_right hjn' (by positivity)
        rwa [mul_div_cancel₀ _ hnpos.ne'] at this
      have hjδ0 : 0 ≤ (j : ℝ) * δ := by positivity
      rcases le_total 0 κ with hk | hk
      · have : m - j * (δ * κ) ≥ m - q * κ := by nlinarith
        exact le_trans (min_le_right _ _) this
      · have : m - j * (δ * κ) ≥ m := by nlinarith
        exact le_trans (min_le_left _ _) this
    have : δ * sin β ^ 2 < μ := by
      have h7 : q * sin β ^ 2 / μ < n := hn
      rw [div_lt_iff₀ hμpos] at h7
      rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ hnpos]
      linarith
    linarith
  have hdP : TileData R P0.sa P0.ca P0.sb P0.cb := by rw [h1, h2, h3, h4]; exact hd0
  have hδQ : IsQ δ := by
    rw [hδ]; exact hqQ.div (IsQ.ofNat n)
  have hmQ : IsQ m := by
    have : m = p * (sin α * sin β) := by rw [hm]; ring
    rw [this]; exact hpQ.mul hd0.hsasb
  have hcQ := c1dx_q hdP δ hδQ
  have hsbpos : 0 < δ * P0.sb ^ 2 := by have := P0.hsb; positivity
  obtain ⟨-, hj⟩ := hHyp
  let OK : ℝ → Prop := fun m' => IsQ m' ∧ 0 < m' ∧ δ * P0.sb ^ 2 < m' - (c1of P0 δ + dxof P0 δ)
  have hbase : ∀ m', OK m' → RatSimDiss R.Δ (T (c1of P0 δ) (dxof P0 δ) (hof P0 δ) m' 1) :=
    fun m' ⟨hq', hpos, hw⟩ => strip_base_rat hdP δ hδpos hδQ m' hpos hq' hw
  have hHypA : HypA (c1of P0 δ) (dxof P0 δ) OK n m := by
    refine ⟨hmpos, fun j h1' h2' => ?_, fun j hjn => ?_⟩
    · have := hj j h1' h2'; linarith
    · have hj1 := hj (j + 1) (by omega) (by omega)
      push_cast at hj1
      have e : m - (j : ℝ) * (c1of P0 δ + dxof P0 δ) - (c1of P0 δ + dxof P0 δ) = m - ((j : ℝ) + 1) * (c1of P0 δ + dxof P0 δ) := by ring
      refine ⟨hmQ.sub ((IsQ.ofNat j).mul hcQ), ?_, by rw [e]; exact hj1⟩
      rcases le_total (c1of P0 δ + dxof P0 δ) 0 with hc | hc
      · have h0 : (0 : ℝ) ≤ (j : ℝ) * (-(c1of P0 δ + dxof P0 δ)) := mul_nonneg (by positivity) (by linarith)
        nlinarith [hmpos]
      · linarith
  have key := strips_ind_gen (fun K => RatSimDiss R.Δ K)
    (fun v K hK => RatSimDiss.translate hK (pt v))
    (fun K1 K2 c h1' h2' a1 a2 => RatSimDiss.union_hsep h1' h2' c a1 a2)
    (c1of P0 δ) (dxof P0 δ) (hof P0 δ) (hof_pos P0 δ hδpos) OK hbase n hn1 m hHypA
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hq' : q = n * δ := by rw [hδ]; field_simp
  have hEq : QuadSet (0, 0) (m, 0) (m - q * (sin α * sin β * cos (α + β)), q * (sin α * sin β * sin (α + β)))
      (sin α * q * sin (α + β) * cos β, q * (sin α * sin β * sin (α + β))) =
      T (c1of P0 δ) (dxof P0 δ) (hof P0 δ) m (n : ℝ) := by
    unfold T c1of dxof hof
    rw [hsg0, hcab, h1, h3, h4, hq']
    apply quad_congr <;> refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rw [hEq]
  exact key

end Erdos634.L95C.Strips
