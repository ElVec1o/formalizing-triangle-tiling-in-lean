import Mathlib
import Erdos634.Draft.Wk30L44Print
import Erdos634.Draft.LaczFormalIIcSpoke4

/-!
# Wk33Translate: "same type pair on the same side of XY  =>  translated copy" (DCG 48, Lemmas 4.3 (ii), 4.4 (ii)) (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemmas 4.3, 4.4), Beeson, Beeson-Zhang, Beeson-Rosu.

The printed conclusion of Lemma 4.3 (ii) / 4.4 (ii) is "every triangle supported by XY is a translated copy of Delta".  Wk30 (`Wk30L44Print`) stated it as "same type pair along XY" plus the length
`|XY| = k a` (resp. `k c`).  Here the missing step is proved: two tiles of a congruent dissection that both have a left step along the same direction `d`, tail of type `a` and head of type `b`
(the same ordered pair), are translates of each other: the translation vector is the difference of the tails, and it carries the vertices of the first tile onto those of the second, respecting
the model labelling (`idx`).  Planar core: `three_pt_unique` (a point is determined by its distances to two points and by the side of the line through them).

* `translate_of_pair` : tile-level statement (any two tiles, any `d`).
* `translate_carrier` : the same as a set statement (`carrier` of the second tile is the image of the carrier of the first under `x -> x + v`).
* `lemma43_ii_translate`, `lemma44_ii_translate` : the Wk30 polygon forms with the conclusion "every tile of the walk along `XY` is a translated copy of the given tile Delta" in place of
  "has the same type pair".

Remaining DIFFERENCES (unchanged from Wk30): triangle-target form not used here (polygon target); 4.4 (ii) propagates from the first tile only; "normal" is `#alpha = #beta = #gamma`.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk33

variable {N M : ℕ} [NeZero M]

/-- **Planar core**: a vector `w` is determined by its norm, the norm of `w - h` and the sign of `crs h w` (`h != 0`). -/
theorem three_pt_unique {w w' h : V2} (hh : h ≠ 0) (h1 : nsq w = nsq w') (h2 : nsq (w.1 - h.1, w.2 - h.2) = nsq (w'.1 - h.1, w'.2 - h.2))
    (hp : 0 < crs h w) (hp' : 0 < crs h w') : w = w' := by
  have hn := nsq_pos hh
  have hdt : dt h w = dt h w' := by
    unfold nsq dt at *; simp only at *; nlinarith
  have hc2 : crs h w ^ 2 = crs h w' ^ 2 := by
    have a1 := crs_dt_sq h w
    have a2 := crs_dt_sq h w'
    rw [h1, hdt] at a1
    nlinarith
  have hc : crs h w = crs h w' := by
    have := (pow_left_inj₀ hp.le hp'.le two_ne_zero).mp hc2
    exact this
  have i1 : ∀ x : V2, x.1 * nsq h = h.1 * dt h x - h.2 * crs h x := fun x => by unfold nsq dt crs; ring
  have i2 : ∀ x : V2, x.2 * nsq h = h.2 * dt h x + h.1 * crs h x := fun x => by unfold nsq dt crs; ring
  have e1 : w.1 * nsq h = w'.1 * nsq h := by rw [i1, i1, hdt, hc]
  have e2 : w.2 * nsq h = w'.2 * nsq h := by rw [i2, i2, hdt, hc]
  exact Prod.ext (mul_right_cancel₀ hn.ne' e1) (mul_right_cancel₀ hn.ne' e2)

private theorem fin3_third {a b x y : Fin 3} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
  revert a b x y; decide

private theorem fin3_cover {x y z : Fin 3} (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) (k : Fin 3) : k = x ∨ k = y ∨ k = z := by
  revert x y z k; decide

/-- **Same ordered type pair on a left step along the same direction `d` => translated copy.**  If tile `j1` has a left step `U1 -> U1'` and tile `j2` a left step `U2 -> U2'` along `d`,
and both have the type `a` at the tail and `b` at the head, then every vertex of tile `j1`, moved by `U2 - U1`, is a vertex of tile `j2` carrying the same model label. -/
theorem translate_of_pair (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    {j1 j2 : Fin N} {d : V2} {U1 U1' U2 U2' : Plane} (h1 : TriStep (D.tile j1) d U1 U1') (h2 : TriStep (D.tile j2) d U2 U2') {a b : Fin 3}
    (ha1 : TyAt D idx j1 U1 a) (hb1 : TyAt D idx j1 U1' b) (ha2 : TyAt D idx j2 U2 a) (hb2 : TyAt D idx j2 U2' b) :
    ∀ k, ∃ k', (D.tile j2).pts k' = (D.tile j1).pts k + (U2 - U1) ∧ idx j2 k' = idx j1 k := by
  obtain ⟨kk1, f1, g1, hk1, hf1, hfk1, hgk1, hgf1, hpar1, hleft1⟩ := h1
  obtain ⟨kk2, f2, g2, hk2, hf2, hfk2, hgk2, hgf2, hpar2, hleft2⟩ := h2
  have ia1 : idx j1 kk1 = a := (tyAt_iff hk1 a).mp ha1
  have ib1 : idx j1 f1 = b := (tyAt_iff hf1 b).mp hb1
  have ia2 : idx j2 kk2 = a := (tyAt_iff hk2 a).mp ha2
  have ib2 : idx j2 f2 = b := (tyAt_iff hf2 b).mp hb2
  have hab : a ≠ b := by
    rw [← ia1, ← ib1]; intro h; exact hfk1 ((idx j1).injective h).symm
  -- the third labels agree
  have hg : idx j1 g1 = idx j2 g2 := by
    refine fin3_third hab ?_ ?_ ?_ ?_
    · rw [← ia1]; intro h; exact hgk1 ((idx j1).injective h)
    · rw [← ib1]; intro h; exact hgf1 ((idx j1).injective h)
    · rw [← ia2]; intro h; exact hgk2 ((idx j2).injective h)
    · rw [← ib2]; intro h; exact hgf2 ((idx j2).injective h)
  -- distances
  have dKF : dist U1 U1' = dist U2 U2' := by
    rw [← hk1, ← hf1, ← hk2, ← hf2, hidx, hidx, ia1, ib1, ia2, ib2]
  have dKG : dist ((D.tile j1).pts g1) U1 = dist ((D.tile j2).pts g2) U2 := by
    rw [← hk1, ← hk2, hidx, hidx, ia1, ia2, hg]
  have dFG : dist ((D.tile j1).pts g1) U1' = dist ((D.tile j2).pts g2) U2' := by
    rw [← hf1, ← hf2, hidx, hidx, ib1, ib2, hg]
  -- direction
  have hd0 : d ≠ 0 := hpar1.ne_right
  obtain ⟨c1, hc1, hcw1⟩ := hpar1.smul
  obtain ⟨c2, hc2, hcw2⟩ := hpar2.smul
  have hnd := nsq_pos hd0
  have hc : c1 = c2 := by
    have n1 : nsq (toV2 (U1' - U1)) = dist U1' U1 ^ 2 := nsq_toV2_sub _ _
    have n2 : nsq (toV2 (U2' - U2)) = dist U2' U2 ^ 2 := nsq_toV2_sub _ _
    rw [dist_comm] at n1 n2
    rw [dKF] at n1
    have : nsq (toV2 (U1' - U1)) = nsq (toV2 (U2' - U2)) := by rw [n1, n2]
    rw [hcw1, hcw2] at this
    unfold nsq at this hnd
    simp only at this hnd
    have h3 : (c1 ^ 2 - c2 ^ 2) * (d.1 ^ 2 + d.2 ^ 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h | h
    · nlinarith
    · linarith
  subst hc
  have hv : toV2 (U2' - U2) = toV2 (U1' - U1) := by rw [hcw1, hcw2]
  -- the third vertices
  set w1 : V2 := toV2 ((D.tile j1).pts g1 - U1) with hw1
  set w2 : V2 := toV2 ((D.tile j2).pts g2 - U2) with hw2
  set hh : V2 := toV2 (U1' - U1) with hhh
  have hhne : hh ≠ 0 := by
    rw [hcw1]; intro h
    apply hd0
    have e1 : c1 * d.1 = 0 := congrArg Prod.fst h
    have e2 : c1 * d.2 = 0 := congrArg Prod.snd h
    exact Prod.ext ((mul_eq_zero.mp e1).resolve_left hc1.ne') ((mul_eq_zero.mp e2).resolve_left hc1.ne')
  have hcr1 : 0 < crs hh w1 := by
    have : crs hh w1 = c1 * crs d w1 := by rw [hcw1]; unfold crs; ring
    rw [this]; exact mul_pos hc1 hleft1
  have hcr2 : 0 < crs hh w2 := by
    have : crs hh w2 = c1 * crs d w2 := by rw [hcw1]; unfold crs; ring
    rw [this]; exact mul_pos hc1 hleft2
  have hn1 : nsq w1 = nsq w2 := by
    rw [hw1, hw2, nsq_toV2_sub, nsq_toV2_sub, dKG]
  have hn2 : nsq (w1.1 - hh.1, w1.2 - hh.2) = nsq (w2.1 - hh.1, w2.2 - hh.2) := by
    have e1 : (w1.1 - hh.1, w1.2 - hh.2) = toV2 ((D.tile j1).pts g1 - U1') := by
      rw [hw1, hhh]; unfold toV2; ext <;> simp <;> ring
    have e2 : (w2.1 - hh.1, w2.2 - hh.2) = toV2 ((D.tile j2).pts g2 - U2') := by
      rw [hw2, ← hv]; unfold toV2; ext <;> simp <;> ring
    rw [e1, e2, nsq_toV2_sub, nsq_toV2_sub, dFG]
  have hww : w1 = w2 := three_pt_unique hhne hn1 hn2 hcr1 hcr2
  -- assemble
  have hpt : ∀ (x y : Plane), toV2 x = toV2 y → x = y := by
    intro x y h
    ext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have key_g : (D.tile j2).pts g2 = (D.tile j1).pts g1 + (U2 - U1) := by
    apply hpt
    have e1 : toV2 ((D.tile j1).pts g1 - U1) = toV2 ((D.tile j2).pts g2 - U2) := hww
    unfold toV2 at e1 ⊢
    have a1 := congrArg Prod.fst e1
    have a2 := congrArg Prod.snd e1
    simp only [PiLp.sub_apply, PiLp.add_apply] at a1 a2 ⊢
    ext <;> simp only [PiLp.sub_apply, PiLp.add_apply] <;> linarith
  have key_f : (D.tile j2).pts f2 = (D.tile j1).pts f1 + (U2 - U1) := by
    apply hpt
    have hv' : toV2 (U2' - U2) = toV2 (U1' - U1) := hv.trans hhh
    have a1 := congrArg Prod.fst hv'
    have a2 := congrArg Prod.snd hv'
    unfold toV2 at a1 a2 ⊢
    simp only [PiLp.sub_apply, PiLp.add_apply] at a1 a2 ⊢
    rw [hf1, hf2]
    ext <;> simp only [PiLp.sub_apply, PiLp.add_apply] <;> linarith
  have key_k : (D.tile j2).pts kk2 = (D.tile j1).pts kk1 + (U2 - U1) := by
    rw [hk1, hk2]; abel
  intro k
  have hcases : k = kk1 ∨ k = f1 ∨ k = g1 := fin3_cover hfk1 hgk1 hgf1 k
  rcases hcases with rfl | rfl | rfl
  · exact ⟨kk2, key_k, by rw [ia1, ia2]⟩
  · exact ⟨f2, key_f, by rw [ib1, ib2]⟩
  · exact ⟨g2, key_g, hg.symm⟩

/-- **Set form**: under the hypotheses of `translate_of_pair` the carrier of tile `j2` is the carrier of tile `j1` translated by `U2 - U1`. -/
theorem translate_carrier (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    {j1 j2 : Fin N} {d : V2} {U1 U1' U2 U2' : Plane} (h1 : TriStep (D.tile j1) d U1 U1') (h2 : TriStep (D.tile j2) d U2 U2') {a b : Fin 3}
    (ha1 : TyAt D idx j1 U1 a) (hb1 : TyAt D idx j1 U1' b) (ha2 : TyAt D idx j2 U2 a) (hb2 : TyAt D idx j2 U2' b) :
    (D.tile j2).carrier = (fun x => x + (U2 - U1)) '' (D.tile j1).carrier := by
  have f12 := translate_of_pair D idx hidx h1 h2 ha1 hb1 ha2 hb2
  have f21 := translate_of_pair D idx hidx h2 h1 ha2 hb2 ha1 hb1
  have hr : Set.range (D.tile j2).pts = (fun x => x + (U2 - U1)) '' Set.range (D.tile j1).pts := by
    ext x; constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨k', hk'⟩ := f21 k
      refine ⟨(D.tile j1).pts k', ⟨k', rfl⟩, ?_⟩
      show (D.tile j1).pts k' + (U2 - U1) = _
      have : (D.tile j1).pts k' = (D.tile j2).pts k + (U1 - U2) := hk'.1
      rw [this]; abel
    · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
      obtain ⟨k', hk'⟩ := f12 k
      exact ⟨k', hk'.1⟩
  unfold Tri.carrier
  rw [hr]
  let A : Plane →ᵃ[ℝ] Plane := (AffineEquiv.constVAdd ℝ Plane (U2 - U1)).toAffineMap
  have hA : ∀ x, A x = x + (U2 - U1) := fun x => by simp [A, add_comm]
  have himg : (fun x => x + (U2 - U1)) '' convexHull ℝ (Set.range (D.tile j1).pts) = A '' convexHull ℝ (Set.range (D.tile j1).pts) := by
    ext x; simp [hA]
  have himg2 : (fun x => x + (U2 - U1)) '' Set.range (D.tile j1).pts = A '' Set.range (D.tile j1).pts := by
    ext x; simp [hA]
  rw [himg2, ← AffineMap.image_convexHull, himg]

/-- **Printed Lemma 4.3 (ii), polygon form, with the printed conclusion "every triangle supported by `XY` is a translated copy of `Delta`".**  Same hypotheses as
`Wk30L44.lemma43_ii_poly_print`, with `Delta` = tile `e1` of the walk, having the type pair `(a,b)` on `XY`.  Every tile `e` of the walk is the translate of `Delta` by `e.tail - e1.tail`,
with the vertex correspondence respecting the model labels; moreover `|XY| = m a`. -/
theorem lemma43_ii_translate (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) (i : Fin M)
    (hnormal : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      (cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2) ∧ ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) V H')
    {L : List (Fin N × Plane × Plane)} (W : WalkT D.toRegionDissection (toV2 (P.e i)) (P.v i) (P.v (i + 1)) L)
    {a b : Fin 3} (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) {e1 : Fin N × Plane × Plane} (he1 : e1 ∈ L)
    (h1 : TyAt D idx e1.1 e1.2.1 a ∧ TyAt D idx e1.1 e1.2.2 b) :
    (∀ e ∈ L, ∀ k, ∃ k', (D.tile e.1).pts k' = (D.tile e1.1).pts k + (e.2.1 - e1.2.1) ∧ idx e.1 k' = idx e1.1 k) ∧
      ∃ m : ℕ, 0 < m ∧ P.side i = m * slen D 0 := by
  obtain ⟨hall, hm⟩ := Wk30L44.lemma43_ii_poly_print D P hreg idx hidx hidxA hregc hnc i hnormal W hab ⟨e1, he1, h1⟩
  refine ⟨fun e he => ?_, hm⟩
  exact translate_of_pair D idx hidx (walkT_mem_step W e1 he1) (walkT_mem_step W e he) h1.1 h1.2 (hall e he).1 (hall e he).2

/-- **Printed Lemma 4.4 (ii), polygon form, with the printed conclusion "translated copy of `Delta`".**  Same hypotheses as `Wk30L44.lemma44_ii_poly_print` (first tile `e0` of the walk is
`Delta`); every tile of the walk is the translate of `e0` by `e.tail - e0.tail` (labels respected) and `|XY| = m c`.  The propagation of the pair is
`side_labels_propagate` (`LaczFormalIIcSpoke4`). -/
theorem lemma44_ii_translate (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hnc : NotComb (slen D 2) (slen D 0) (slen D 1)) (i : Fin M)
    (hnormal : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2)
    {L : List (Fin N × Plane × Plane)} (W : WalkT D.toRegionDissection (toV2 (P.e i)) (P.v i) (P.v (i + 1)) L)
    {e0 : Fin N × Plane × Plane} (hf : L.head? = some e0)
    {a b : Fin 3} (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) (h0 : TyAt D idx e0.1 e0.2.1 a ∧ TyAt D idx e0.1 e0.2.2 b) :
    (∀ e ∈ L, ∀ k, ∃ k', (D.tile e.1).pts k' = (D.tile e0.1).pts k + (e.2.1 - e0.2.1) ∧ idx e.1 k' = idx e0.1 k) ∧
      ∃ m : ℕ, 0 < m ∧ P.side i = m * slen D 2 := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hC : CaseC D idx := ⟨hidx, hidxA, hregc, Wk30L44.notComb_swap hnc⟩
  have hnormv : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1 := by
    intro V hv ⟨t, ht0, ht1, hVt⟩
    exact Wk30L44.edge_normal_counts D P hreg idx hidxA i ht0 ht1 hVt hv (hnormal V hv ⟨t, ht0, ht1, hVt⟩)
  have hall := side_labels_propagate D P hreg idx hC i hnormv W hf hab h0
  have he0 : e0 ∈ L := List.mem_of_mem_head? hf
  refine ⟨fun e he => ?_, edge_multiple_c D P hreg idx hC i hnormv W hf hab h0⟩
  exact translate_of_pair D idx hidx (walkT_mem_step W e0 he0) (walkT_mem_step W e he) h0.1 h0.2 (hall e he).1 (hall e he).2

end Wk33
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Wk33.three_pt_unique
#print axioms Erdos634.Draft.LaczFormal.RG.Wk33.translate_of_pair
#print axioms Erdos634.Draft.LaczFormal.RG.Wk33.translate_carrier
#print axioms Erdos634.Draft.LaczFormal.RG.Wk33.lemma43_ii_translate
#print axioms Erdos634.Draft.LaczFormal.RG.Wk33.lemma44_ii_translate
