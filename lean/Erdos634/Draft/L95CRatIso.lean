import Erdos634.Draft.L95CRatMain

/-!
# L95C RatIso: Lemma 2.2(iii) for a rational tile, all angles, as a rational similar dissection (Lemma 2.2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
The isosceles base case `L22I_K P` (the tile `C H B` with `HB = q sa^2` rational, and the trapezoid pieces of (ii)) and the isosceles strip induction of `L95CStrips`, for the glue predicate `RatSimDiss R.Δ`.
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.CertCoord Erdos634.L95C.L22 Erdos634.L95C.Gen Erdos634.L95C Erdos634.LaczL35 Real

theorem RatPar.tile_iso {R : RTri} {P : Par} (h : RatPar R P) :
    RatSimTile R.Δ (triN (L22_C P) (L22_H P) (L22_B P) (by
      have := L22I_pos P 0; simp only [L22I_pcs, D3, det3] at this ⊢; intro hh; linarith)) := by
  obtain ⟨r, hr⟩ := h.hq.mul h.hsa2
  have hpos : 0 < P.q * P.sa ^ 2 := by have := P.hq; have := P.hsa; positivity
  have hr0 : (0 : ℝ) ≤ r := by rw [← hr]; exact hpos.le
  refine ratsimtile_of_simto R _ _ _ _ (P.sa ^ 2) (P.sb ^ 2) (P.sg ^ 2) h.hprop1 h.hprop2 (L22I_sim P) r ?_
  apply dist_q_of_dsq _ _ r hr0
  rw [← hr]
  simp only [dsq, L22_H, L22_B]
  ring

theorem iso_base_rat {R : RTri} {P : Par} (h : RatPar R P) : RatSimDiss R.Δ (L22I_K P) := by
  obtain ⟨hcov, hd⟩ := L22I_tiling P
  have d : ∀ i j : Fin 5, i ≠ j → Disjoint (interior (L22I_tl P i).carrier) (interior (L22I_tl P j).carrier) :=
    fun i j hij => hd hij
  have c3 : (L22I_tl P 3).carrier ∪ (L22I_tl P 4).carrier = convexHull ℝ {pt (L22_A P), pt (L22_F P), pt (L22_E P), pt (L22_D P)} :=
    (hull_quad_eq (L22I_pos P 3) (L22I_pos P 4) (D3_Fn_pos P).le (D3_FED_pos P).le).symm
  have e0 : (L22I_tl P 0).carrier = (triN (L22_C P) (L22_H P) (L22_B P) (by
      have := L22I_pos P 0; simp only [L22I_pcs, D3, det3] at this ⊢; intro hh; linarith)).carrier := by
    rw [carrier_triN]; show (tri _ _ _ _).carrier = _
    rw [carrier_tri]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have e1 : (L22I_tl P 1).carrier = (triN (L22_E P) (L22_B P) (L22_C P) (by
      have := L22_sf1 P; simp only [D3, det3] at this ⊢; intro hh; linarith)).carrier := by
    rw [carrier_triN]; show (tri _ _ _ _).carrier = _
    rw [carrier_tri]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have e2 : (L22I_tl P 2).carrier = (triN (L22_B P) (L22_F P) (L22_E P) (by
      have := L22_sf2 P; simp only [D3, det3] at this ⊢; intro hh; linarith)).carrier := by
    rw [carrier_triN]; show (tri _ _ _ _).carrier = _
    rw [carrier_tri]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have t0 : RatSimDiss R.Δ (L22I_tl P 0).carrier := by rw [e0]; exact ratSimDiss_single' _ h.tile_iso
  have t1 : RatSimDiss R.Δ (L22I_tl P 1).carrier := by rw [e1]; exact ratSimDiss_single' _ h.tile0
  have t2 : RatSimDiss R.Δ (L22I_tl P 2).carrier := by rw [e2]; exact ratSimDiss_single' _ h.tile1
  have t34 : RatSimDiss R.Δ ((L22I_tl P 3).carrier ∪ (L22I_tl P 4).carrier) := by rw [c3]; exact h.para
  have cl : ∀ i, IsClosed (L22I_tl P i).carrier := fun i => (L22I_tl P i).isCompact.isClosed
  have d34 : ∀ k : Fin 5, k ≠ 3 → k ≠ 4 →
      Disjoint (interior (L22I_tl P k).carrier) (interior ((L22I_tl P 3).carrier ∪ (L22I_tl P 4).carrier)) :=
    fun k h3 h4 => (disjoint_interior_union' (cl 3) (d 3 k (Ne.symm h3)) (d 4 k (Ne.symm h4))).symm
  have s01 := RatSimDiss.union t0 t1 (d 0 1 (by decide))
  have d01_2 : Disjoint (interior ((L22I_tl P 0).carrier ∪ (L22I_tl P 1).carrier)) (interior (L22I_tl P 2).carrier) :=
    disjoint_interior_union' (cl 0) (d 0 2 (by decide)) (d 1 2 (by decide))
  have s012 := RatSimDiss.union s01 t2 d01_2
  have d01_34 : Disjoint (interior ((L22I_tl P 0).carrier ∪ (L22I_tl P 1).carrier)) (interior ((L22I_tl P 3).carrier ∪ (L22I_tl P 4).carrier)) :=
    disjoint_interior_union' (cl 0) (d34 0 (by decide) (by decide)) (d34 1 (by decide) (by decide))
  have d012_34 : Disjoint (interior (((L22I_tl P 0).carrier ∪ (L22I_tl P 1).carrier) ∪ (L22I_tl P 2).carrier))
      (interior ((L22I_tl P 3).carrier ∪ (L22I_tl P 4).carrier)) :=
    disjoint_interior_union' ((cl 0).union (cl 1)) d01_34 (d34 2 (by decide) (by decide))
  have s := RatSimDiss.union s012 t34 d012_34
  rw [← hcov]
  have : (⋃ i, (L22I_tl P i).carrier) = (((L22I_tl P 0).carrier ∪ (L22I_tl P 1).carrier) ∪ (L22I_tl P 2).carrier) ∪
      ((L22I_tl P 3).carrier ∪ (L22I_tl P 4).carrier) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    try simp [Fin.exists_fin_succ]
    try tauto
  rw [this]; exact s

theorem iso_strip_base_rat {R : RTri} {P0 : Par} (hd : TileData R P0.sa P0.ca P0.sb P0.cb) (δ : ℝ) (hδ : 0 < δ) (hδQ : IsQ δ)
    (m : ℝ) (h1 : 0 < m - δ * P0.sa ^ 2) (h2 : δ * P0.sb ^ 2 < m - δ * P0.sa ^ 2 - (c1of P0 δ + dxof P0 δ)) (hmQ : IsQ m) :
    RatSimDiss R.Δ (T (dxof P0 δ) (dxof P0 δ) (hof P0 δ) m 1) := by
  have hsb := P0.hsb; have hsa := P0.hsa
  set mP : ℝ := m - δ * P0.sa ^ 2 with hmP
  have hp : 0 < mP / (P0.sa * P0.sb) := by positivity
  have hpm : mP / (P0.sa * P0.sb) * P0.sa * P0.sb = mP := by field_simp
  have hfx : 0 < mP / (P0.sa * P0.sb) * P0.sa * P0.sb - 2 * P0.ca * P0.cb * δ * P0.sa * P0.sb + 2 * δ * P0.sa ^ 2 * P0.sb ^ 2
      - δ * P0.sa ^ 2 - δ * P0.sb ^ 2 := by
    rw [fx_real P0.sa P0.ca P0.sb P0.cb _ δ P0.hB, hpm]
    unfold c1of dxof Par.sg at h2
    linarith
  let P : Par := { P0 with p := mP / (P0.sa * P0.sb), q := δ, hp := hp, hq := hδ, hfx := hfx }
  have hmPQ : IsQ mP := hmQ.sub (hδQ.mul hd.hsa2)
  have hR : RatPar R P := RatPar.of_data hd (hmPQ.div hd.hsasb) hδQ
  have := iso_base_rat hR
  have hK := iso_K_eq P
  have e2 : dxof P P.q = dxof P0 δ := rfl
  have e3 : hof P P.q = hof P0 δ := rfl
  have e4 : P.p * P.sa * P.sb + P.q * P.sa ^ 2 = m := by
    show mP / (P0.sa * P0.sb) * P0.sa * P0.sb + δ * P0.sa ^ 2 = m
    rw [hpm, hmP]; ring
  rw [e2, e3, e4] at hK
  rw [hK] at this
  exact this

theorem lemma22iii_rat_aux (R : RTri) (α β p0 q0 : ℝ) (hαd : α = vang R.Δ 0) (hβd : β = vang R.Δ 1)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < π) (hp0 : 0 < p0) (hq0 : 0 < q0) (hp0Q : IsQ p0) (hq0Q : IsQ q0)
    (hDC : 2 * q0 * cos β < p0) :
    RatSimDiss R.Δ (QuadSet (0, 0) (p0 * sin α * sin β, 0)
        (p0 * sin α * sin β - q0 * sin α * sin β * cos β, q0 * sin α * sin β * sin β)
        (q0 * sin α * sin β * cos β, q0 * sin α * sin β * sin β)) := by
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
  set m : ℝ := p0 * sin α * sin β with hm
  set D2 : ℝ := 2 * sin α * sin β * q0 * cos β with hD2
  have hmpos : 0 < m := by positivity
  have hwpos : 0 < m - D2 := by
    have : m - D2 = sin α * sin β * (p0 - 2 * q0 * cos β) := by rw [hm, hD2]; ring
    rw [this]; have := mul_pos hsa hsb; nlinarith
  set μ : ℝ := min m (m - D2) with hμ
  have hμpos : 0 < μ := lt_min hmpos hwpos
  set C0 : ℝ := sin α ^ 2 + |sin α * sin (α + 2 * β)| + sin β ^ 2 with hC0
  have hC0pos : 0 < C0 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (q0 * sin β * C0 / (sin (α + β) * μ))
  have hnpos : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos
  set δ : ℝ := q0 * sin β / (n * sin (α + β)) with hδ
  have hδpos : 0 < δ := by positivity
  have hdx : dxof P0 δ = sin α * sin β * q0 * cos β / n := by
    unfold dxof; rw [hsg0, h1, h4, hδ]; field_simp
  have hκ : c1of P0 δ + dxof P0 δ = δ * (sin α * sin (α + 2 * β)) := by
    unfold c1of dxof
    rw [hsg0, hcab, hs3, h1, h3, h4]
    ring
  have hδC : δ * C0 < μ := by
    have h7 : q0 * sin β * C0 / (sin (α + β) * μ) < n := hn
    rw [div_lt_iff₀ (by positivity)] at h7
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hmj : ∀ j : ℕ, j ≤ n → μ ≤ m - j * (dxof P0 δ + dxof P0 δ) := by
    intro j hj
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
    have e : (j : ℝ) * (dxof P0 δ + dxof P0 δ) = ((j : ℝ) / n) * D2 := by
      rw [hdx, hD2]; field_simp; ring
    rw [e]
    have ht0 : 0 ≤ (j : ℝ) / n := by positivity
    have ht1 : (j : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact hjn
    rcases le_total 0 D2 with hk | hk
    · have h8 := mul_le_mul_of_nonneg_right ht1 hk
      have : m - D2 ≤ m - ((j : ℝ) / n) * D2 := by linarith
      exact le_trans (min_le_right _ _) this
    · have h8 := mul_nonpos_of_nonneg_of_nonpos ht0 hk
      have : m ≤ m - ((j : ℝ) / n) * D2 := by linarith
      exact le_trans (min_le_left _ _) this
  have hOK : ∀ x : ℝ, μ ≤ x → 0 < x - δ * P0.sa ^ 2 ∧ δ * P0.sb ^ 2 < x - δ * P0.sa ^ 2 - (c1of P0 δ + dxof P0 δ) := by
    intro x hx
    rw [hκ, h1, h3]
    have hC0e : δ * C0 = δ * sin α ^ 2 + δ * |sin α * sin (α + 2 * β)| + δ * sin β ^ 2 := by rw [hC0]; ring
    have hk1 := mul_nonneg hδpos.le (abs_nonneg (sin α * sin (α + 2 * β)))
    have hk2 := mul_nonneg hδpos.le (sq_nonneg (sin β))
    have hk3 := mul_le_mul_of_nonneg_left (le_abs_self (sin α * sin (α + 2 * β))) hδpos.le
    have hxg : δ * C0 < x := lt_of_lt_of_le hδC hx
    constructor <;> linarith
  have hh := hof_pos P0 δ hδpos
  have hdP : TileData R P0.sa P0.ca P0.sb P0.cb := by rw [h1, h2, h3, h4]; exact hd0
  have hsgQ : IsQ (sin β / sin (α + β)) := by
    have e : sin β / sin (α + β) = (sin β * sin (α + β)) / (sin (α + β) ^ 2) := by field_simp
    rw [e]
    have hs1 : IsQ (sin β * sin (α + β)) := by
      have : sin β * sin (α + β) = (sin α * sin β) * cos β + cos α * (sin β) ^ 2 := by rw [sin_add]; ring
      rw [this]; exact (hd0.hsasb.mul hd0.cb_q).add (hd0.ca_q.mul hd0.hsb2)
    have hs2 : IsQ (sin (α + β) ^ 2) := by
      have : sin (α + β) ^ 2 = (sin α) ^ 2 * (cos β) ^ 2 + 2 * cos α * cos β * (sin α * sin β) + (cos α) ^ 2 * (sin β) ^ 2 := by rw [sin_add]; ring
      rw [this]
      exact (((hd0.hsa2.mul (hd0.cb_q.pow 2)).add (((IsQ.two.mul hd0.ca_q).mul hd0.cb_q).mul hd0.hsasb)).add ((hd0.ca_q.pow 2).mul hd0.hsb2))
    exact hs1.div hs2
  have hδQ : IsQ δ := by
    have e : δ = q0 * (sin β / sin (α + β)) / n := by rw [hδ]; field_simp
    rw [e]; exact (hq0Q.mul hsgQ).div (IsQ.ofNat n)
  have hmQ : IsQ m := by
    have : m = p0 * (sin α * sin β) := by rw [hm]; ring
    rw [this]; exact hp0Q.mul hd0.hsasb
  have hdxQ : IsQ (dxof P0 δ) := by
    have e : dxof P0 δ = δ * P0.cb * (P0.sa * (P0.sa * P0.cb + P0.ca * P0.sb)) := by unfold dxof Par.sg; ring
    rw [e]
    have hsq : IsQ (P0.sa * (P0.sa * P0.cb + P0.ca * P0.sb)) := by
      have : P0.sa * (P0.sa * P0.cb + P0.ca * P0.sb) = P0.sa ^ 2 * P0.cb + P0.ca * (P0.sa * P0.sb) := by ring
      rw [this]; exact (hdP.hsa2.mul hdP.cb_q).add (hdP.ca_q.mul hdP.hsasb)
    exact (hδQ.mul hdP.cb_q).mul hsq
  have key := strips_ind_gen (fun K => RatSimDiss R.Δ K)
    (fun v K hK => RatSimDiss.translate hK (pt v))
    (fun K1 K2 c h1' h2' a1 a2 => RatSimDiss.union_hsep h1' h2' c a1 a2)
    (dxof P0 δ) (dxof P0 δ) (hof P0 δ) hh
    (fun x => IsQ x ∧ 0 < x - δ * P0.sa ^ 2 ∧ δ * P0.sb ^ 2 < x - δ * P0.sa ^ 2 - (c1of P0 δ + dxof P0 δ))
    (fun x hx => iso_strip_base_rat hdP δ hδpos hδQ x hx.2.1 hx.2.2 hx.1) n hn1 m
    ⟨hmpos, fun j _ hjn => by have := hmj j hjn; linarith,
      fun j hjn => ⟨hmQ.sub ((IsQ.ofNat j).mul (hdxQ.add hdxQ)), hOK _ (hmj j hjn.le)⟩⟩
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hhn : (n : ℝ) * hof P0 δ = q0 * sin α * sin β * sin β := by
    unfold hof; rw [hsg0, h1, h3, hδ]; field_simp
  have hdn : (n : ℝ) * dxof P0 δ = q0 * sin α * sin β * cos β := by
    rw [hdx]; field_simp
  have hEq : QuadSet (0, 0) (m, 0) (m - q0 * sin α * sin β * cos β, q0 * sin α * sin β * sin β)
      (q0 * sin α * sin β * cos β, q0 * sin α * sin β * sin β) =
      T (dxof P0 δ) (dxof P0 δ) (hof P0 δ) m (n : ℝ) := by
    unfold T
    rw [hhn, hdn]
  rw [hEq]
  exact key


end Erdos634.L95C.Strips
