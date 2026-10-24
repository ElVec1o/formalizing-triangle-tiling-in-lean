import Erdos634.Draft.BeesonRF22E
import Erdos634.Draft.BeesonRF22D
import Erdos634.Draft.BeesonIso5a

/-!
# Beeson, "Tilings of an isosceles triangle" (arXiv 1206.1974 v7), Lemma 11.9, polygon form (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.9, 10.1, 11.2, 11.8), Rosu, Zhang, Laczkovich (DCG 48 (2012)), Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`l11_9_poly`: a dissection of a convex polygon `P` by the tile `t (k^2, m^2-k^2, km)` with angles `(alpha, pi - 3 alpha, 2 alpha)` (H1), the corner `A = v_{k+1}` of angle `alpha`, a walk
`L1 ++ e :: L2` of tiles along the side `k+1` from `A` to `v_{k+2}`; the step `e = (i, X0, X1)` has no vertex at `A` (`L1 <> []`).  Then the third vertex `R` of the tile `i` does NOT lie on
the side `k` (the leg at `A`, `R <> A`).  This is Lemma 11.9 for the leg at `A`; the leg at the other base corner is the same statement for the reversed orientation (not done here).
PRINTED GAP REPAIRED (see `BeesonRF22A` and internal working notes): the print compares `|RP|` with sums of edges supported by `RP`, for which the needed properties were
proved only for `AR`.  Here the law of cosines in `R A X0`, `R A X1` gives two integer equations, `BeesonRF22A.l119_arith_r` shows that only `(|RX0|, |X0X1|, |X1R|) = (a,b,c)` with `|A X0| = a`
(excluded by `l119_x_ne_a`) or `(b,a,c)` with `|A X0| = b` survives, and the latter is excluded by `chord_arith` (one step) and `two_gamma_false` (two gamma corners at `X0`).
Printed Step "P does not share a vertex with T1" is NOT used separately: it is the case `(b,a,c)`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N : ℕ}

theorem rf22_slen_inj (C : CongruentRegionDissection N) (hab : slen C 0 ≠ slen C 1) (hac : slen C 0 ≠ slen C 2) (hbc : slen C 1 ≠ slen C 2)
    {u v : Fin 3} (h : slen C u = slen C v) : u = v := by
  fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; simp_all [Ne.symm])

theorem l11_9_poly (C : CongruentRegionDissection N) [HasFansC C.toRegionDissection] (P : ConvPoly 3) (hreg : C.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts (idx i k)) (C.model.pts (idx i k')))
    (hidxA : ∀ i v, C.model.angleAt (idx i v) = (C.tile i).angleAt v)
    (hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0) (hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0)
    (hα : ¬ ∃ r : ℚ, C.model.angleAt 0 = (r : ℝ) * Real.pi)
    (hab : slen C 0 ≠ slen C 1) (hac : slen C 0 ≠ slen C 2) (hbc : slen C 1 ≠ slen C 2)
    {t : ℝ} (ht : 0 < t) {kt mt : ℕ} (hcop : Nat.Coprime kt mt) (hlt : kt < mt) (hm2 : mt < 2 * kt)
    (ea : slen C 0 = t * (kt : ℝ) ^ 2) (eb : slen C 1 = t * ((mt : ℝ) ^ 2 - (kt : ℝ) ^ 2)) (ec : slen C 2 = t * ((kt : ℝ) * mt))
    (k : Fin 3) (hi0 : P.angle (k + 1) = C.model.angleAt 0)
    {L1 L2 : List (Fin N × Plane × Plane)} {e : Fin N × Plane × Plane}
    (W : WalkT C.toRegionDissection (toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) (L1 ++ e :: L2)) (hL1 : L1 ≠ [])
    {R : Plane} {lam : ℝ} (hl1 : lam < 1) (hR : R = (1 - lam) • P.v k + lam • P.v (k + 1))
    {gR : Fin 3} (hRt : (C.tile e.1).pts gR = R) (hRX0 : R ≠ e.2.1) (hRX1 : R ≠ e.2.2) : False := by
  obtain ⟨i, X0, X1⟩ := e
  simp only at hRt hRX0 hRX1
  have hk2 : 2 ≤ kt := by omega
  obtain ⟨W1, W2⟩ := walkT_split W rfl
  obtain ⟨-, hS, W3⟩ := walkT_cons_inv' W2
  simp only at W1
  obtain ⟨T, hT0, hX0, hTpos⟩ := walk_smul W1
  obtain ⟨T3, hT3, hX3, -⟩ := walk_smul W3
  have hT : 0 < T := hTpos hL1
  obtain ⟨kk, f, g', hk, hf, hfk, hg'k, hg'f, hpar, hleft⟩ := id hS
  obtain ⟨c1, hc1, hc1e⟩ := hpar.smul
  have hX1X0 : X1 - X0 = c1 • P.e (k + 1) := by
    apply toV2_inj'
    rw [hc1e]; unfold toV2; ext <;> simp
  have hecons := crs_consecutive_pos P (k + 1)
  have hecons' := crs_consecutive_pos P k
  have hu0 : P.e (k + 1) ≠ 0 := by
    intro h; rw [h] at hecons; unfold toV2 crs at hecons; simp at hecons
  have hu0' : P.e k ≠ 0 := by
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
  have hT1 : T < 1 := by linarith
  have hRA : R - P.v (k + 1) = (1 - lam) • (P.v k - P.v (k + 1)) := by
    rw [hR]; module
  have hr : 0 < 1 - lam := by linarith
  have hBA : P.v k ≠ P.v (k + 1) := by
    intro h
    apply hu0'
    show P.v (k + 1) - P.v k = 0
    rw [h]; simp
  have hRA' : R ≠ P.v (k + 1) := by
    intro h
    have : (1 - lam) • (P.v k - P.v (k + 1)) = 0 := by rw [← hRA, h]; simp
    rcases smul_eq_zero.mp this with h' | h'
    · linarith
    · exact hBA (sub_eq_zero.mp h')
  -- the geometry
  have hX0' : X0 - P.v (k + 1) = T • (P.v (k + 1 + 1) - P.v (k + 1)) := hX0
  have hX1X0' : X1 - X0 = c1 • (P.v (k + 1 + 1) - P.v (k + 1)) := hX1X0
  obtain ⟨G0, G1⟩ := Erdos634.Draft.BeesonRF22D.l119_geom hT hc1 hr hRA hX0' hX1X0'
  have hang : cornerAngle (P.v k) (P.v (k + 1)) (P.v (k + 1 + 1)) = C.model.angleAt 0 := by
    rw [← hi0]; unfold ConvPoly.angle; simp
  rw [hang] at G0 G1
  have hrel : slen C 2 ^ 2 = slen C 0 ^ 2 + slen C 0 * slen C 1 := by
    rw [ea, eb, ec]; ring
  have hcos := cos_alpha C hrel
  have hco : 2 * (t * (kt : ℝ) ^ 2) * Real.cos (C.model.angleAt 0) = t * ((kt : ℝ) * mt) := by
    rw [← ea, ← ec]; exact hcos
  -- the tile's sides
  obtain ⟨kk', f', hk', hf', hf'k, hgk, hgf, dUU, dUR, dUR'⟩ := tile_perm C idx hidx hS hRt hRX0 hRX1
  have hkk : kk' = kk := (C.tile i).indep.injective (hk'.trans hk.symm)
  have hff : f' = f := (C.tile i).indep.injective (hf'.trans hf.symm)
  subst hkk hff
  -- integer shapes
  set sl : Fin 3 → ℤ := ![(kt : ℤ) ^ 2, (mt : ℤ) ^ 2 - (kt : ℤ) ^ 2, (kt : ℤ) * mt] with hsl
  have hslen : ∀ j : Fin 3, slen C j = t * ((sl j : ℤ) : ℝ) := by
    intro j; fin_cases j
    · simp [hsl, ea]
    · simp [hsl, eb]
    · simp [hsl, ec]
  have hidx_ne1 : idx i f' ≠ idx i gR := fun h => hgf ((idx i).injective h).symm
  have hidx_ne2 : idx i f' ≠ idx i kk' := fun h => hf'k ((idx i).injective h)
  have hidx_ne3 : idx i gR ≠ idx i kk' := fun h => hgk ((idx i).injective h)
  have hperm := perm_sl (kt : ℤ) (mt : ℤ) _ _ _ hidx_ne1 hidx_ne2 hidx_ne3
  -- the walk L1: lengths
  have hstep : ∀ e0 ∈ L1, TriStep (C.tile e0.1) (toV2 (P.e (k + 1))) e0.2.1 e0.2.2 := walkT_mem_step W1
  have hds : ∀ y ∈ L1.map (fun e0 => dist e0.2.1 e0.2.2), y = slen C 0 ∨ y = slen C 1 ∨ y = slen C 2 := by
    intro y hy
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hy
    obtain ⟨kk0, f0, g0, -, -, -, -, -, hd0⟩ := step_third C idx hidx (hstep e0 he0)
    rw [hd0]
    rcases (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) (idx e0.1 g0) with h | h | h <;> rw [h] <;> simp
  obtain ⟨na, nb, nc, hlen, hsumL, hbL, hcL⟩ := Erdos634.Draft.BeesonIso5a.sum_abc_cnt (slen C 0) (slen C 1) (slen C 2) hab hac hbc _ hds
  have hdsum := walkT_dist_sum W1
  rw [hsumL] at hdsum
  -- first step is not an a-edge
  have hfirst : ∃ y ∈ L1.map (fun e0 => dist e0.2.1 e0.2.2), y ≠ slen C 0 := by
    rcases L1 with _ | ⟨⟨i0, Y0, Y1⟩, L1'⟩
    · exact absurd rfl hL1
    · obtain ⟨hY0, hS0, -⟩ := walkT_cons_inv' W1
      obtain ⟨kk0, f0, g0, hk0, hf0, -, -, -, -⟩ := id hS0
      have hl0 := corner_label0 C P hreg idx hidxA hβ hγ hα k hi0 (j := i0) (kk := kk0) hk0
      refine ⟨dist Y0 Y1, List.mem_map.mpr ⟨(i0, Y0, Y1), List.mem_cons_self .., rfl⟩, ?_⟩
      have hS0' : TriStep (C.tile i0) (toV2 (P.e (k + 1))) Y0 Y1 := by rw [hY0]; exact hS0
      have hk0' : (C.tile i0).pts kk0 = Y0 := by rw [hY0]; exact hk0
      exact step_ne_a C idx hidx hab hac hS0' ⟨kk0, Or.inl hk0', hl0⟩
  have hnbc : 1 ≤ nb + nc := by
    obtain ⟨y, hy, hyne⟩ := hfirst
    rcases hds y hy with h | h | h
    · exact absurd h hyne
    · have := hbL ⟨y, hy, h⟩; omega
    · have := hcL ⟨y, hy, h⟩; omega
  -- integer data
  set x' : ℤ := (na : ℤ) * (kt : ℤ) ^ 2 + (nb : ℤ) * ((mt : ℤ) ^ 2 - (kt : ℤ) ^ 2) + (nc : ℤ) * ((kt : ℤ) * mt) with hx'
  have hxR : dist (P.v (k + 1)) X0 = t * (x' : ℝ) := by
    rw [← hdsum, hx']; push_cast; rw [ea, eb, ec]; ring
  have hxpos : 0 < dist (P.v (k + 1)) X0 := by
    rw [dist_comm, dist_eq_norm, hX0, norm_smul, Real.norm_of_nonneg hT.le]
    exact mul_pos hT (norm_pos_iff.mpr hu0)
  have hx'pos : 0 < x' := by
    have : (0 : ℝ) < (x' : ℝ) := (mul_pos_iff_of_pos_left ht).mp (hxR ▸ hxpos)
    exact_mod_cast this
  have hcopZ : IsCoprime (kt : ℤ) (mt : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hkZ : (2 : ℤ) ≤ kt := by exact_mod_cast hk2
  have hltZ : (kt : ℤ) < mt := by exact_mod_cast hlt
  have hm2Z : (mt : ℤ) < 2 * kt := by exact_mod_cast hm2
  -- the equations
  have hxd : dist X0 (P.v (k + 1)) = t * (x' : ℝ) := by rw [dist_comm]; exact hxR
  obtain ⟨F1, F2⟩ := Erdos634.Draft.BeesonRF22D.l119_scale (t := t) (K := (kt : ℝ)) (M := (mt : ℝ))
    (x := dist X0 (P.v (k + 1))) (S := dist R (P.v (k + 1))) (l := dist R X0) (q := dist X0 X1) (n := dist R X1)
    (co := Real.cos (C.model.angleAt 0)) ht (by exact_mod_cast (by omega : 0 < kt)) hco G0 G1
  have hl' : dist R X0 = t * ((sl (idx i f') : ℤ) : ℝ) := by rw [dist_comm, dUR, hslen]
  have hq' : dist X0 X1 = t * ((sl (idx i gR) : ℤ) : ℝ) := by rw [dUU, hslen]
  have hn' : dist R X1 = t * ((sl (idx i kk') : ℤ) : ℝ) := by rw [dist_comm, dUR', hslen]
  have ht0 : t ≠ 0 := ht.ne'
  have e1 : dist X0 (P.v (k + 1)) / t = (x' : ℝ) := by rw [hxd]; field_simp
  have e2 : dist R X0 / t = ((sl (idx i f') : ℤ) : ℝ) := by rw [hl']; field_simp
  have e3 : dist X0 X1 / t = ((sl (idx i gR) : ℤ) : ℝ) := by rw [hq']; field_simp
  have e4 : dist R X1 / t = ((sl (idx i kk') : ℤ) : ℝ) := by rw [hn']; field_simp
  rw [e1, e2] at F1
  rw [e1, e3, e4] at F2
  have hmain := Erdos634.Draft.BeesonRF22A.l119_arith_r (kt : ℤ) (mt : ℤ) hkZ hltZ hm2Z hcopZ x' (sl (idx i f')) (sl (idx i gR)) (sl (idx i kk'))
    (dist R (P.v (k + 1)) / t) hx'pos hperm (by push_cast at F1 ⊢; exact F1) (by push_cast at F2 ⊢; exact F2)
  rcases hmain with ⟨-, hx, -, -, -⟩ | ⟨hl, hx, hq, hn⟩
  · -- the a-case: `AX0 = a` with a first edge that is not an `a` edge
    exact Erdos634.Draft.BeesonRF22A.l119_x_ne_a (kt : ℤ) (mt : ℤ) hkZ hltZ hm2Z hcopZ na nb nc hnbc (by rw [← hx']; exact hx)
  · -- the b-case: `AX0 = b`
    have hxb : dist (P.v (k + 1)) X0 = slen C 1 := by rw [hxR, hx, eb]; push_cast; ring
    have hL1len : L1.length = 1 := by
      by_contra hne
      have h2 : 2 ≤ na + nb + nc := by
        have : 1 ≤ L1.length := List.length_pos_iff.mpr hL1
        rw [List.length_map] at hlen
        omega
      exact Erdos634.Draft.BeesonIso3a.chord_arith ht hcop hlt hm2 ea eb ec (l := dist (P.v (k + 1)) X0) (Or.inr (Or.inl hxb)) h2 hdsum.symm
    obtain ⟨⟨i0, Y0, Y1⟩, rfl⟩ := List.length_eq_one_iff.mp hL1len
    obtain ⟨hY0, hS1, W4⟩ := walkT_cons_inv' W1
    have hY1 : Y1 = X0 := walkT_nil_inv' W4
    obtain ⟨kk0, f0, g0, hk0, hf0, hf0k, hg0k, hg0f, hd0⟩ := step_third C idx hidx hS1
    have hY0' : Y0 = P.v (k + 1) := hY0
    have hl00 : idx i0 kk0 = 0 := corner_label0 C P hreg idx hidxA hβ hγ hα k hi0 hk0
    have hg01 : idx i0 g0 = 1 := rf22_slen_inj C hab hac hbc (by rw [← hd0, hY1]; exact hxb)
    have hf02 : idx i0 f0 = 2 := by
      have n1 : idx i0 f0 ≠ 0 := fun h => hf0k ((idx i0).injective (h.trans hl00.symm))
      have n2 : idx i0 f0 ≠ 1 := fun h => hg0f ((idx i0).injective (hg01.trans h.symm))
      revert n1 n2; generalize idx i0 f0 = z; revert z; decide
    -- the labels of the tile of the step X0 -> X1
    have hlab1 : idx i f' = 1 := rf22_slen_inj C hab hac hbc (by rw [hslen, hl, eb]; push_cast; ring)
    have hlab2 : idx i gR = 0 := rf22_slen_inj C hab hac hbc (by rw [hslen, hq, ea]; push_cast; ring)
    have hlab3 : idx i kk' = 2 := rf22_slen_inj C hab hac hbc (by rw [hslen, hn, ec]; push_cast; ring)
    have hne : i0 ≠ i := by
      intro heq
      subst heq
      have : kk0 = gR := (idx i0).injective (hl00.trans hlab2.symm)
      subst this
      apply hRA'
      rw [← hRt, hk0]
    have hE : X0 = (1 - T) • P.v (k + 1) + T • P.v (k + 1 + 1) := by
      have : X0 = P.v (k + 1) + T • (P.v (k + 1 + 1) - P.v (k + 1)) := by rw [← hX0']; abel
      rw [this]; module
    have h1 : (C.tile i0).pts f0 = X0 := hf0.trans hY1
    exact two_gamma_false C P hreg idx hidxA hβ hγ hα (k + 1) hT hT1 hE hne h1 hk' hf02 hlab3

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.l11_9_poly
