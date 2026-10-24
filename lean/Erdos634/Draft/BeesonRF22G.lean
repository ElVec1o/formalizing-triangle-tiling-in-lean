import Erdos634.Draft.BeesonRF22F

/-!
# Beeson, "Tilings of an isosceles triangle" (arXiv 1206.1974 v7), Lemma 11.9, polygon form, the OTHER base corner (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.9, 10.1, 11.2, 11.8), Rosu, Zhang, Laczkovich (DCG 48 (2012)), Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`l11_9_poly_C`: the mirror of `l11_9_poly`: the corner `C = v_{k+2}` of angle `alpha` (the end of the base side `k+1`), a walk `L1 ++ e :: L2` along the side with `L2 <> []`
(`e` has no vertex at `C`), the leg at `C` is the side `k+2`.  The third vertex `R` of the tile of `e` is not on that side (`R <> C`).  Proof: the same as `l11_9_poly` with the
roles of the two ends exchanged (law of cosines at `C`, the edges `L2` from `X1` to `C`, the LAST step of `L2` has its end at `C`, hence is not an `a` edge).
Together with `l11_9_poly` this is Lemma 11.9 (a tile supported by the base with no vertex at either base corner has no vertex on either leg), in polygon form.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N : ℕ}

theorem walkT_last_mem {D : RegionDissection N} {d : V2} {X Y : Plane} {L : List (Fin N × Plane × Plane)}
    (W : WalkT D d X Y L) (hL : L ≠ []) : ∃ e0 ∈ L, e0.2.2 = Y := by
  induction W with
  | nil X => exact absurd rfl hL
  | @cons i X X' Y L hS W ih =>
    by_cases h : L = []
    · subst h
      have := walkT_nil_inv' W
      exact ⟨(i, X, X'), List.mem_cons_self .., this⟩
    · obtain ⟨e0, he0, he⟩ := ih h
      exact ⟨e0, List.mem_cons_of_mem _ he0, he⟩

theorem l11_9_poly_C (C : CongruentRegionDissection N) [HasFansC C.toRegionDissection] (P : ConvPoly 3) (hreg : C.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts (idx i k)) (C.model.pts (idx i k')))
    (hidxA : ∀ i v, C.model.angleAt (idx i v) = (C.tile i).angleAt v)
    (hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0) (hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0)
    (hα : ¬ ∃ r : ℚ, C.model.angleAt 0 = (r : ℝ) * Real.pi)
    (hab : slen C 0 ≠ slen C 1) (hac : slen C 0 ≠ slen C 2) (hbc : slen C 1 ≠ slen C 2)
    {t : ℝ} (ht : 0 < t) {kt mt : ℕ} (hcop : Nat.Coprime kt mt) (hlt : kt < mt) (hm2 : mt < 2 * kt)
    (ea : slen C 0 = t * (kt : ℝ) ^ 2) (eb : slen C 1 = t * ((mt : ℝ) ^ 2 - (kt : ℝ) ^ 2)) (ec : slen C 2 = t * ((kt : ℝ) * mt))
    (k : Fin 3) (hi1 : P.angle (k + 1 + 1) = C.model.angleAt 0)
    {L1 L2 : List (Fin N × Plane × Plane)} {e : Fin N × Plane × Plane}
    (W : WalkT C.toRegionDissection (toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) (L1 ++ e :: L2)) (hL2 : L2 ≠ [])
    {R : Plane} {lam : ℝ} (hl1 : lam < 1) (hR : R = (1 - lam) • P.v (k + 1 + 1 + 1) + lam • P.v (k + 1 + 1))
    {gR : Fin 3} (hRt : (C.tile e.1).pts gR = R) (hRX0 : R ≠ e.2.1) (hRX1 : R ≠ e.2.2) : False := by
  obtain ⟨i, X0, X1⟩ := e
  simp only at hRt hRX0 hRX1
  have hk2 : 2 ≤ kt := by omega
  obtain ⟨W1, W2⟩ := walkT_split W rfl
  obtain ⟨-, hS, W3⟩ := walkT_cons_inv' W2
  obtain ⟨T, hT0, hX0, -⟩ := walk_smul W1
  obtain ⟨T3, hT3, hX3, hT3pos⟩ := walk_smul W3
  have hT3' : 0 < T3 := hT3pos hL2
  obtain ⟨kk, f, g', hk, hf, hfk, hg'k, hg'f, hpar, hleft⟩ := id hS
  obtain ⟨c1, hc1, hc1e⟩ := hpar.smul
  have hX1X0 : X1 - X0 = c1 • P.e (k + 1) := by
    apply toV2_inj'
    rw [hc1e]; unfold toV2; ext <;> simp
  have hecons := crs_consecutive_pos P (k + 1)
  have hecons' := crs_consecutive_pos P (k + 1 + 1)
  have hu0 : P.e (k + 1) ≠ 0 := by
    intro h; rw [h] at hecons; unfold toV2 crs at hecons; simp at hecons
  have hu0' : P.e (k + 1 + 1) ≠ 0 := by
    intro h; rw [h] at hecons'; unfold toV2 crs at hecons'; simp at hecons'
  have hsum : T + c1 + T3 = 1 := by
    have h1 : P.v (k + 1 + 1) - P.v (k + 1) = (T3 + c1 + T) • P.e (k + 1) := by
      have : P.v (k + 1 + 1) - P.v (k + 1) = (P.v (k + 1 + 1) - X1) + (X1 - X0) + (X0 - P.v (k + 1)) := by abel
      rw [this, hX3, hX1X0, hX0]; module
    have h2 : P.v (k + 1 + 1) - P.v (k + 1) = (1 : ℝ) • P.e (k + 1) := by rw [one_smul]; rfl
    have h3 : (T3 + c1 + T - 1) • P.e (k + 1) = 0 := by
      rw [sub_smul, ← h1, h2]; simp
    have := (smul_eq_zero.mp h3).resolve_right hu0
    linarith
  have hRA : R - P.v (k + 1 + 1) = (1 - lam) • (P.v (k + 1 + 1 + 1) - P.v (k + 1 + 1)) := by
    rw [hR]; module
  have hr : 0 < 1 - lam := by linarith
  have hBA : P.v (k + 1 + 1 + 1) ≠ P.v (k + 1 + 1) := by
    intro h
    apply hu0'
    show P.v (k + 1 + 1 + 1) - P.v (k + 1 + 1) = 0
    rw [h]; simp
  have hRA' : R ≠ P.v (k + 1 + 1) := by
    intro h
    have : (1 - lam) • (P.v (k + 1 + 1 + 1) - P.v (k + 1 + 1)) = 0 := by rw [← hRA, h]; simp
    rcases smul_eq_zero.mp this with h' | h'
    · linarith
    · exact hBA (sub_eq_zero.mp h')
  -- the geometry at the corner C = v (k+2)
  have hX1' : X1 - P.v (k + 1 + 1) = T3 • (P.v (k + 1) - P.v (k + 1 + 1)) := by
    have : X1 - P.v (k + 1 + 1) = -(P.v (k + 1 + 1) - X1) := by abel
    rw [this, hX3]
    have : P.e (k + 1) = P.v (k + 1 + 1) - P.v (k + 1) := rfl
    rw [this]; module
  have hX0X1' : X0 - X1 = c1 • (P.v (k + 1) - P.v (k + 1 + 1)) := by
    have : X0 - X1 = -(X1 - X0) := by abel
    rw [this, hX1X0]
    have : P.e (k + 1) = P.v (k + 1 + 1) - P.v (k + 1) := rfl
    rw [this]; module
  obtain ⟨G0, G1⟩ := Erdos634.Draft.BeesonRF22D.l119_geom hT3' hc1 hr hRA hX1' hX0X1'
  have hang : cornerAngle (P.v (k + 1 + 1 + 1)) (P.v (k + 1 + 1)) (P.v (k + 1)) = C.model.angleAt 0 := by
    rw [← hi1]; unfold ConvPoly.angle cornerAngle
    rw [EuclideanGeometry.angle_comm]; simp
  rw [hang] at G0 G1
  have hrel : slen C 2 ^ 2 = slen C 0 ^ 2 + slen C 0 * slen C 1 := by
    rw [ea, eb, ec]; ring
  have hcos := cos_alpha C hrel
  have hco : 2 * (t * (kt : ℝ) ^ 2) * Real.cos (C.model.angleAt 0) = t * ((kt : ℝ) * mt) := by
    rw [← ea, ← ec]; exact hcos
  obtain ⟨kk', f', hk', hf', hf'k, hgk, hgf, dUU, dUR, dUR'⟩ := tile_perm C idx hidx hS hRt hRX0 hRX1
  have hkk : kk' = kk := (C.tile i).indep.injective (hk'.trans hk.symm)
  have hff : f' = f := (C.tile i).indep.injective (hf'.trans hf.symm)
  subst hkk hff
  set sl : Fin 3 → ℤ := ![(kt : ℤ) ^ 2, (mt : ℤ) ^ 2 - (kt : ℤ) ^ 2, (kt : ℤ) * mt] with hsl
  have hslen : ∀ j : Fin 3, slen C j = t * ((sl j : ℤ) : ℝ) := by
    intro j; fin_cases j
    · simp [hsl, ea]
    · simp [hsl, eb]
    · simp [hsl, ec]
  have hidx_ne1 : idx i kk' ≠ idx i gR := fun h => hgk ((idx i).injective h).symm
  have hidx_ne2 : idx i kk' ≠ idx i f' := fun h => hf'k ((idx i).injective h).symm
  have hidx_ne3 : idx i gR ≠ idx i f' := fun h => hgf ((idx i).injective h)
  have hperm := perm_sl (kt : ℤ) (mt : ℤ) _ _ _ hidx_ne1 hidx_ne2 hidx_ne3
  -- the walk L2 (from X1 to C): lengths
  have hstep : ∀ e0 ∈ L2, TriStep (C.tile e0.1) (toV2 (P.e (k + 1))) e0.2.1 e0.2.2 := walkT_mem_step W3
  have hds : ∀ y ∈ L2.map (fun e0 => dist e0.2.1 e0.2.2), y = slen C 0 ∨ y = slen C 1 ∨ y = slen C 2 := by
    intro y hy
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hy
    obtain ⟨kk0, f0, g0, -, -, -, -, -, hd0⟩ := step_third C idx hidx (hstep e0 he0)
    rw [hd0]
    rcases (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) (idx e0.1 g0) with h | h | h <;> rw [h] <;> simp
  obtain ⟨na, nb, nc, hlen, hsumL, hbL, hcL⟩ := Erdos634.Draft.BeesonIso5a.sum_abc_cnt (slen C 0) (slen C 1) (slen C 2) hab hac hbc _ hds
  have hdsum := walkT_dist_sum W3
  rw [hsumL] at hdsum
  -- the last step is not an a-edge
  have hfirst : ∃ y ∈ L2.map (fun e0 => dist e0.2.1 e0.2.2), y ≠ slen C 0 := by
    obtain ⟨e0, he0, hend⟩ := walkT_last_mem W3 hL2
    have hS0 := hstep e0 he0
    obtain ⟨kk0, f0, g0, hk0, hf0, -, -, -, -⟩ := id hS0
    have hl0 := corner_label0 C P hreg idx hidxA hβ hγ hα (k + 1) hi1 (j := e0.1) (kk := f0) (by rw [hf0, hend])
    refine ⟨dist e0.2.1 e0.2.2, List.mem_map.mpr ⟨e0, he0, rfl⟩, ?_⟩
    exact step_ne_a C idx hidx hab hac hS0 ⟨f0, Or.inr hf0, hl0⟩
  have hnbc : 1 ≤ nb + nc := by
    obtain ⟨y, hy, hyne⟩ := hfirst
    rcases hds y hy with h | h | h
    · exact absurd h hyne
    · have := hbL ⟨y, hy, h⟩; omega
    · have := hcL ⟨y, hy, h⟩; omega
  set x' : ℤ := (na : ℤ) * (kt : ℤ) ^ 2 + (nb : ℤ) * ((mt : ℤ) ^ 2 - (kt : ℤ) ^ 2) + (nc : ℤ) * ((kt : ℤ) * mt) with hx'
  have hxR : dist X1 (P.v (k + 1 + 1)) = t * (x' : ℝ) := by
    rw [← hdsum, hx']; push_cast; rw [ea, eb, ec]; ring
  have hxpos : 0 < dist X1 (P.v (k + 1 + 1)) := by
    rw [dist_eq_norm, hX1', norm_smul, Real.norm_of_nonneg hT3'.le]
    have : P.v (k + 1) - P.v (k + 1 + 1) ≠ 0 := by
      intro h; apply hu0
      show P.v (k + 1 + 1) - P.v (k + 1) = 0
      have := sub_eq_zero.mp h; rw [this]; simp
    exact mul_pos hT3' (norm_pos_iff.mpr this)
  have hx'pos : 0 < x' := by
    have : (0 : ℝ) < (x' : ℝ) := (mul_pos_iff_of_pos_left ht).mp (hxR ▸ hxpos)
    exact_mod_cast this
  have hcopZ : IsCoprime (kt : ℤ) (mt : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hkZ : (2 : ℤ) ≤ kt := by exact_mod_cast hk2
  have hltZ : (kt : ℤ) < mt := by exact_mod_cast hlt
  have hm2Z : (mt : ℤ) < 2 * kt := by exact_mod_cast hm2
  obtain ⟨F1, F2⟩ := Erdos634.Draft.BeesonRF22D.l119_scale (t := t) (K := (kt : ℝ)) (M := (mt : ℝ))
    (x := dist X1 (P.v (k + 1 + 1))) (S := dist R (P.v (k + 1 + 1))) (l := dist R X1) (q := dist X1 X0) (n := dist R X0)
    (co := Real.cos (C.model.angleAt 0)) ht (by exact_mod_cast (by omega : 0 < kt)) hco G0 G1
  have hl' : dist R X1 = t * ((sl (idx i kk') : ℤ) : ℝ) := by rw [dist_comm, dUR', hslen]
  have hq' : dist X1 X0 = t * ((sl (idx i gR) : ℤ) : ℝ) := by rw [dist_comm, dUU, hslen]
  have hn' : dist R X0 = t * ((sl (idx i f') : ℤ) : ℝ) := by rw [dist_comm, dUR, hslen]
  have ht0 : t ≠ 0 := ht.ne'
  have e1 : dist X1 (P.v (k + 1 + 1)) / t = (x' : ℝ) := by rw [hxR]; field_simp
  have e2 : dist R X1 / t = ((sl (idx i kk') : ℤ) : ℝ) := by rw [hl']; field_simp
  have e3 : dist X1 X0 / t = ((sl (idx i gR) : ℤ) : ℝ) := by rw [hq']; field_simp
  have e4 : dist R X0 / t = ((sl (idx i f') : ℤ) : ℝ) := by rw [hn']; field_simp
  rw [e1, e2] at F1
  rw [e1, e3, e4] at F2
  have hmain := Erdos634.Draft.BeesonRF22A.l119_arith_r (kt : ℤ) (mt : ℤ) hkZ hltZ hm2Z hcopZ x' (sl (idx i kk')) (sl (idx i gR)) (sl (idx i f'))
    (dist R (P.v (k + 1 + 1)) / t) hx'pos hperm (by push_cast at F1 ⊢; exact F1) (by push_cast at F2 ⊢; exact F2)
  rcases hmain with ⟨-, hx, -, -, -⟩ | ⟨hl, hx, hq, hn⟩
  · exact Erdos634.Draft.BeesonRF22A.l119_x_ne_a (kt : ℤ) (mt : ℤ) hkZ hltZ hm2Z hcopZ na nb nc hnbc (by rw [← hx']; exact hx)
  · have hxb : dist X1 (P.v (k + 1 + 1)) = slen C 1 := by rw [hxR, hx, eb]; push_cast; ring
    have hL2len : L2.length = 1 := by
      by_contra hne
      have h2 : 2 ≤ na + nb + nc := by
        have : 1 ≤ L2.length := List.length_pos_iff.mpr hL2
        rw [List.length_map] at hlen
        omega
      exact Erdos634.Draft.BeesonIso3a.chord_arith ht hcop hlt hm2 ea eb ec (l := dist X1 (P.v (k + 1 + 1))) (Or.inr (Or.inl hxb)) h2 hdsum.symm
    obtain ⟨⟨i0, Y0, Y1⟩, rfl⟩ := List.length_eq_one_iff.mp hL2len
    obtain ⟨hY0, hS1, W4⟩ := walkT_cons_inv' W3
    have hY1 : Y1 = P.v (k + 1 + 1) := (walkT_nil_inv' W4)
    obtain ⟨kk0, f0, g0, hk0, hf0, hf0k, hg0k, hg0f, hd0⟩ := step_third C idx hidx hS1
    have hl00 : idx i0 f0 = 0 := corner_label0 C P hreg idx hidxA hβ hγ hα (k + 1) hi1 (hf0.trans hY1)
    have hg01 : idx i0 g0 = 1 := rf22_slen_inj C hab hac hbc (by rw [← hd0, hY1]; exact hxb)
    have hkk02 : idx i0 kk0 = 2 := by
      have n1 : idx i0 kk0 ≠ 0 := fun h => hf0k ((idx i0).injective (hl00.trans h.symm))
      have n2 : idx i0 kk0 ≠ 1 := fun h => hg0k ((idx i0).injective (hg01.trans h.symm))
      revert n1 n2; generalize idx i0 kk0 = z; revert z; decide
    have hlab1 : idx i kk' = 1 := rf22_slen_inj C hab hac hbc (by rw [hslen, hl, eb]; push_cast; ring)
    have hlab2 : idx i gR = 0 := rf22_slen_inj C hab hac hbc (by rw [hslen, hq, ea]; push_cast; ring)
    have hlab3 : idx i f' = 2 := rf22_slen_inj C hab hac hbc (by rw [hslen, hn, ec]; push_cast; ring)
    have hne : i0 ≠ i := by
      intro heq
      subst heq
      have : f0 = gR := (idx i0).injective (hl00.trans hlab2.symm)
      subst this
      apply hRA'
      rw [← hRt, ← hY1, ← hf0]
    have hE : X1 = (1 - (T + c1)) • P.v (k + 1) + (T + c1) • P.v (k + 1 + 1) := by
      have h0 : X1 - P.v (k + 1 + 1) = T3 • (P.v (k + 1) - P.v (k + 1 + 1)) := hX1'
      have hT3e : T3 = 1 - (T + c1) := by linarith
      have : X1 = P.v (k + 1 + 1) + T3 • (P.v (k + 1) - P.v (k + 1 + 1)) := by rw [← h0]; abel
      rw [this, hT3e]; module
    have h1 : (C.tile i0).pts kk0 = X1 := hk0
    exact two_gamma_false C P hreg idx hidxA hβ hγ hα (k + 1) (by linarith : 0 < T + c1) (by linarith : T + c1 < 1) hE hne h1 hf' hkk02 hlab3

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.walkT_last_mem
#print axioms Erdos634.Draft.LaczFormal.RG.l11_9_poly_C
