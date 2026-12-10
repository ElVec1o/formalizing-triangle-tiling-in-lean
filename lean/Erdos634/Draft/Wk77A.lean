import Mathlib
import Erdos634.Draft.Wk33Translate
import Erdos634.Draft.LaczFormalIVcRatBr5b
import Erdos634.Draft.LaczFormalFluxPolyBdy

/-!
# Wk77A: DCG 48 (2012), Lemmas 4.3 (ii) and 4.4 (ii) in the printed geometric form (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemmas 4.3, 4.4), Beeson, Beeson-Zhang.

Printed 4.4 (ii): "if there is a triangle Delta supported by XY such that its angles on the side XY are alpha and beta, then every triangle supported by XY is a translated copy of Delta.  In particular,
the length of XY equals k.c".  (4.3 (ii): the same with beta, gamma and k.a.)  "Supported by XY" is, in the print, "one of the sides is a subset of XY".

Remaining differences of the Wk30/Wk33 forms closed here:
* 4.4 (ii) used the FIRST tile of the walk.  `edge_step_pair_c_back` is the backward local step (from the fourth conjunct of `side_step_all`), and `lemma44_ii_any` takes any tile of the walk.
* "the triangles supported by XY" was a walk `WalkT` given as a hypothesis.  `Supported` is the geometric notion (two vertices of the tile on the side `XY`, listed along the direction of the side);
  `supported_of_two_vertices` gets it from any two distinct vertices on the side, `supported_mem_walk` shows every supported tile occurs in every walk along the side, and `side_walk_exists_poly` gives a walk.
  `lemma43_ii_supported`, `lemma44_ii_supported` have no walk in the statement.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk77

variable {N M : ℕ} [NeZero M]

/-- At a point with counts `(1,1,1)`, corners of two different tiles carry different types. -/
theorem types_ne_of_cnt_one (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) {V : Plane}
    (h1 : cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1) {j j' : Fin N} (hj : j ≠ j') {k k' : Fin 3}
    (hk : (D.tile j).pts k = V) (hk' : (D.tile j').pts k' = V) : idx j k ≠ idx j' k' := by
  classical
  intro he
  have hc : cnt D idx V (idx j k) = 1 := by
    have : ∀ l : Fin 3, cnt D idx V l = 1 := by
      intro l; fin_cases l
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2
    exact this _
  have h2 : 2 ≤ cnt D idx V (idx j k) := by
    unfold cnt
    have : ({(j, k), (j', k')} : Finset (Fin N × Fin 3)) ⊆ Finset.univ.filter (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2 = V ∧ idx p.1 p.2 = idx j k) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [hk]
      · simp [hk', ← he]
    have hcard : ({(j, k), (j', k')} : Finset (Fin N × Fin 3)).card = 2 := by
      rw [Finset.card_pair]
      intro h; exact hj (congrArg Prod.fst h)
    have := Finset.card_le_card this
    rw [hcard] at this
    convert this
  omega

set_option maxHeartbeats 3200000 in
/-- **The backward local step along a side** (the companion of `edge_step_pair_c`): if the tile `j2` STARTING at the interior side vertex `V` has the type pair `(alpha,beta)` or `(beta,alpha)` on the side,
then the tile `j1` ENDING at `V` has the same pair. -/
theorem edge_step_pair_c_back (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (h : CaseC D idx) (i : Fin M) (hnorm : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) → cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {V : Plane} (hV : V = (1 - t) • P.v i + t • P.v (i + 1)) {U U'' : Plane} {j1 j2 : Fin N}
    (h1 : TriStep (D.tile j1) (toV2 (P.e i)) U V) (h2 : TriStep (D.tile j2) (toV2 (P.e i)) V U'')
    (kR fR kL fL : Fin 3) (hR1 : (D.tile j2).pts kR = V) (hR2 : (D.tile j2).pts fR = U'')
    (hL1 : (D.tile j1).pts kL = V) (hL2 : (D.tile j1).pts fL = U) :
    ((idx j2 kR = 0 ∧ idx j2 fR = 1) ∨ (idx j2 kR = 1 ∧ idx j2 fR = 0)) → idx j2 kR = idx j1 fL ∧ idx j2 fR = idx j1 kL := by
  classical
  intro hg
  have hG := h.caseG
  haveI : HasFansC (relabelC D).toRegionDissection := (inferInstance : HasFansC D.toRegionDissection)
  have hvert : ∃ j k, (D.tile j).pts k = V := ⟨j2, kR, hR1⟩
  obtain ⟨pT, F, s1, s2, s3, hpd, hF, hc2, -, hno1, hno2⟩ := edge_vertex_data_n D P hreg idx h i hnorm ht0 ht1 hV hvert
  have hi : V ∈ (D.tile j1).carrier := hL1 ▸ subset_convexHull ℝ _ ⟨kL, rfl⟩
  have hi2 : V ∈ (D.tile j2).carrier := hR1 ▸ subset_convexHull ℝ _ ⟨kR, rfl⟩
  have e1 := fan_start_unique hF hpd h2 hi2
  have e3 := fan_end_unique hF hpd h1 hi
  have hj2 : s1.1 = j2 := by rw [← e1]
  have hj1 : s3.1 = j1 := by rw [← e3]
  have hR2' : Par (toV2 ((D.tile s1.1).pts fR - V)) pT := by
    rw [hj2, hR2]
    obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := h2
    exact hpar.trans hpd.symm
  have hL2' : Par (toV2 ((D.tile s3.1).pts fL - V)) (-pT.1, -pT.2) := by
    rw [hj1, hL2]
    obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := h1
    have hneg : toV2 (U - V) = (-(toV2 (V - U)).1, -(toV2 (V - U)).2) := by
      unfold toV2; ext <;> simp
    rw [hneg]
    exact (par_neg hpar).trans (par_neg hpd).symm
  have hVn : cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1 := hnorm V hvert ⟨t, ht0, ht1, hV⟩
  have hne : ∀ x y : AtV D.toRegionDissection V, x ≠ y → x.1 ≠ y.1 := fun x y hxy e => hxy (Subtype.ext e)
  have hnorm' : ∀ k1 k2 k3, (D.tile s1.1).pts k1 = V → (D.tile s2.1).pts k2 = V → (D.tile s3.1).pts k3 = V →
      relabelCIdx idx s1.1 k1 ≠ relabelCIdx idx s2.1 k2 ∧ relabelCIdx idx s1.1 k1 ≠ relabelCIdx idx s3.1 k3 ∧
      relabelCIdx idx s2.1 k2 ≠ relabelCIdx idx s3.1 k3 := by
    intro k1 k2 k3 a1 a2 a3
    have n1 := types_ne_of_cnt_one D idx hVn (hne _ _ hF.d12) a1 a2
    have n2 := types_ne_of_cnt_one D idx hVn (hne _ _ hF.d13) a1 a3
    have n3 := types_ne_of_cnt_one D idx hVn (hne _ _ hF.d23) a2 a3
    have inj : ∀ (a b : Fin N) (k k' : Fin 3), relabelCIdx idx a k = relabelCIdx idx b k' → idx a k = idx b k' := by
      intro a b k k' e
      unfold relabelCIdx at e
      rw [relabelIdx_apply, relabelIdx_apply] at e
      exact Equiv.injective _ e
    exact ⟨fun e => n1 (inj _ _ _ _ e), fun e => n2 (inj _ _ _ _ e), fun e => n3 (inj _ _ _ _ e)⟩
  have hs0 : slen (relabelC D) 0 = slen D 2 := relabelC_slen0 D
  have := side_step_all (relabelC D) (relabelCIdx idx) hG.hidx V hF hc2 hG.hab hG.hac hnorm' (by rw [hs0]; exact hno1) (by rw [hs0]; exact hno2)
    kR fR kL fL (by rw [hj2]; exact hR1) hR2' (by rw [hj1]; exact hL1) hL2'
  rw [hj2, hj1] at this
  have h3 := this.2.2.2
  unfold relabelCIdx at h3
  rw [relabelIdx_apply, relabelIdx_apply, relabelIdx_apply, relabelIdx_apply] at h3
  have s1' : ∀ x : Fin 3, (Equiv.swap (0 : Fin 3) 2).symm x = 1 ↔ x = 1 := by decide
  have s2' : ∀ x : Fin 3, (Equiv.swap (0 : Fin 3) 2).symm x = 2 ↔ x = 0 := by decide
  have hh := h3 (by
    rcases hg with ⟨a, b⟩ | ⟨a, b⟩
    · right; exact ⟨(s2' _).mpr a, (s1' _).mpr b⟩
    · left; exact ⟨(s1' _).mpr a, (s2' _).mpr b⟩)
  exact ⟨Equiv.injective _ hh.1, Equiv.injective _ hh.2⟩

/-- **Printed Lemma 4.4 (ii), pair propagation from ANY tile of the walk** (the Wk30/Wk33 forms used the first tile). -/
theorem labels_c_any (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (h : CaseC D idx) (i : Fin M) (hnorm : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) → cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1) {L : List (Fin N × Plane × Plane)}
    (W : WalkT D.toRegionDissection (toV2 (P.e i)) (P.v i) (P.v (i + 1)) L) {a b : Fin 3} (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (h0 : ∃ e ∈ L, TyAt D idx e.1 e.2.1 a ∧ TyAt D idx e.1 e.2.2 b) :
    ∀ e ∈ L, TyAt D idx e.1 e.2.1 a ∧ TyAt D idx e.1 e.2.2 b := by
  classical
  have hU : ∃ s : ℝ, 0 ≤ s ∧ toV2 (P.v i - P.v i) = (s * (toV2 (P.e i)).1, s * (toV2 (P.e i)).2) :=
    ⟨0, le_rfl, by unfold toV2; ext <;> simp⟩
  obtain ⟨e1, he1, hR1⟩ := h0
  refine Wk30L44.walk_prop_any D.toRegionDissection P hreg i (fun e => TyAt D idx e.1 e.2.1 a ∧ TyAt D idx e.1 e.2.2 b) ?_ ?_ rfl W hU e1 he1 hR1
  · intro e e2 t ht0 ht1 hVt hX2 hS1 hS2 hRe
    obtain ⟨kk1, f1, hk1, hf1⟩ := step_idx hS1
    obtain ⟨kk2, f2, hk2, hf2⟩ := step_idx hS2
    have ls := edge_step_pair_c D P hreg idx h i hnorm ht0 ht1 hVt (U := e.2.1) (U'' := e2.2.2) (j1 := e.1) (j2 := e2.1) hS1 (by rw [← hX2]; exact hS2)
      kk2 f2 f1 kk1 (by rw [← hX2, ← hk2]) (by rw [hf2]) hf1 hk1
    have ha : idx e.1 kk1 = a := (tyAt_iff hk1 a).mp hRe.1
    have hb : idx e.1 f1 = b := (tyAt_iff hf1 b).mp hRe.2
    have := ls (by rw [ha, hb]; exact hab)
    exact ⟨(tyAt_iff hk2 a).mpr (by rw [this.1, ha]), (tyAt_iff hf2 b).mpr (by rw [this.2, hb])⟩
  · intro e e2 t ht0 ht1 hVt hX2 hS1 hS2 hRe2
    obtain ⟨kk1, f1, hk1, hf1⟩ := step_idx hS1
    obtain ⟨kk2, f2, hk2, hf2⟩ := step_idx hS2
    have ls := edge_step_pair_c_back D P hreg idx h i hnorm ht0 ht1 hVt (U := e.2.1) (U'' := e2.2.2) (j1 := e.1) (j2 := e2.1) hS1 (by rw [← hX2]; exact hS2)
      kk2 f2 f1 kk1 (by rw [← hX2, ← hk2]) (by rw [hf2]) hf1 hk1
    have ha : idx e2.1 kk2 = a := (tyAt_iff hk2 a).mp hRe2.1
    have hb : idx e2.1 f2 = b := (tyAt_iff hf2 b).mp hRe2.2
    have := ls (by rw [ha, hb]; exact hab)
    exact ⟨(tyAt_iff hk1 a).mpr (by rw [← this.1, ha]), (tyAt_iff hf1 b).mpr (by rw [← this.2, hb])⟩

/-! ## "supported by XY" -/

/-- Tile `j` has a side `U -> V` contained in the side `i` of the polygon, listed in the direction of the side.  (`TriStep` includes: `U, V` are distinct vertices of the tile and the third vertex is
strictly to the left.) -/
def Supported (D : RegionDissection N) (P : ConvPoly M) (i : Fin M) (j : Fin N) (U V : Plane) : Prop :=
  TriStep (D.tile j) (toV2 (P.e i)) U V ∧ U ∈ P.sideSet i ∧ V ∈ P.sideSet i

theorem sideSet_param (P : ConvPoly M) (i : Fin M) {U : Plane} (h : U ∈ P.sideSet i) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ U = (1 - t) • P.v i + t • P.v (i + 1) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have : a = 1 - b := by linarith
  subst this
  exact ⟨b, hb, by linarith, rfl⟩

theorem par_of_params (P : ConvPoly M) (i : Fin M) {t t' : ℝ} (h : t < t') :
    Par (toV2 (((1 - t') • P.v i + t' • P.v (i + 1)) - ((1 - t) • P.v i + t • P.v (i + 1)))) (toV2 (P.e i)) := by
  have hne : toV2 (P.e i) ≠ 0 := toV2_ne_zero (P.e_ne_zero P.three_le i)
  have e : toV2 (((1 - t') • P.v i + t' • P.v (i + 1)) - ((1 - t) • P.v i + t • P.v (i + 1))) = ((t' - t) * (toV2 (P.e i)).1, (t' - t) * (toV2 (P.e i)).2) := by
    unfold toV2 ConvPoly.e; ext <;> simp <;> ring
  rw [e]
  have hn := nsq_pos hne
  refine ⟨?_, ?_⟩
  · unfold crs; ring
  · unfold nsq at hn; unfold dt
    simp only at hn ⊢
    have := mul_pos (sub_pos.mpr h) hn
    nlinarith

/-- **The print's "supported"**: any two distinct vertices of a tile lying on the side give a `Supported` side, in one of the two orders. -/
theorem supported_of_two_vertices (D : RegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier) (i : Fin M) (j : Fin N) {k f : Fin 3} (hkf : k ≠ f)
    (hk : (D.tile j).pts k ∈ P.sideSet i) (hf : (D.tile j).pts f ∈ P.sideSet i) :
    Supported D P i j ((D.tile j).pts k) ((D.tile j).pts f) ∨ Supported D P i j ((D.tile j).pts f) ((D.tile j).pts k) := by
  classical
  have main : ∀ k f : Fin 3, k ≠ f → ∀ t t' : ℝ, t < t' → (D.tile j).pts k = (1 - t) • P.v i + t • P.v (i + 1) →
      (D.tile j).pts f = (1 - t') • P.v i + t' • P.v (i + 1) → TriStep (D.tile j) (toV2 (P.e i)) ((D.tile j).pts k) ((D.tile j).pts f) := by
    intro k f hkf t t' htt hk hf
    have h3 : ∀ k f : Fin 3, ∃ g : Fin 3, g ≠ k ∧ g ≠ f := by decide
    obtain ⟨g, hgk, hgf⟩ := h3 k f
    have hpar : Par (toV2 ((D.tile j).pts f - (D.tile j).pts k)) (toV2 (P.e i)) := by
      rw [hk, hf]; exact par_of_params P i htt
    refine ⟨k, f, g, rfl, rfl, hkf.symm, hgk, hgf, hpar, ?_⟩
    have hg : (D.tile j).pts g ∈ P.carrier := hreg ▸ tile_sub_region D j (tile_pt_mem _ g)
    have h0 : 0 ≤ P.c i ((D.tile j).pts g) := (P.mem_carrier_iff _).1 hg i
    have hcrs : crs (toV2 (P.e i)) (toV2 ((D.tile j).pts g - (D.tile j).pts k)) = P.c i ((D.tile j).pts g) := by
      rw [hk]; unfold crs toV2 ConvPoly.c cross2 ConvPoly.e
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hcrs]
    refine lt_of_le_of_ne h0 (fun hz => ?_)
    -- three vertices on one line
    obtain ⟨s, -, hs⟩ := P.edge_param P.three_le hg hz.symm
    have hind := affineIndependent_iff_not_collinear.mp (D.tile j).indep
    apply hind
    rw [collinear_iff_of_mem (Set.mem_range_self (f := (D.tile j).pts) k)]
    refine ⟨P.e i, fun p hp => ?_⟩
    have hl : ∀ p ∈ Set.range (D.tile j).pts, ∃ u : ℝ, p = (1 - u) • P.v i + u • P.v (i + 1) := by
      rintro _ ⟨m, rfl⟩
      have : m = k ∨ m = f ∨ m = g := by
        have h4 : ∀ k f g m : Fin 3, k ≠ f → g ≠ k → g ≠ f → m = k ∨ m = f ∨ m = g := by decide
        exact h4 k f g m hkf hgk hgf
      rcases this with rfl | rfl | rfl
      · exact ⟨t, hk⟩
      · exact ⟨t', hf⟩
      · exact ⟨s, hs⟩
    obtain ⟨u, hu⟩ := hl p hp
    refine ⟨u - t, ?_⟩
    rw [hu, hk, ConvPoly.e, vadd_eq_add]
    module
  obtain ⟨t, -, -, htk⟩ := sideSet_param P i hk
  obtain ⟨t', -, -, htf⟩ := sideSet_param P i hf
  rcases lt_trichotomy t t' with h | h | h
  · exact Or.inl ⟨main k f hkf t t' h htk htf, hk, hf⟩
  · exfalso
    exact hkf ((D.tile j).indep.injective (by rw [htk, htf, h]))
  · exact Or.inr ⟨main f k hkf.symm t' t h htf htk, hf, hk⟩

/-- **Every tile supported by the side occurs in every walk along the side**, with the same endpoints. -/
theorem supported_mem_walk (D : RegionDissection N) (P : ConvPoly M) (i : Fin M) {L : List (Fin N × Plane × Plane)}
    (W : WalkT D (toV2 (P.e i)) (P.v i) (P.v (i + 1)) L) {j : Fin N} {U V : Plane} (h : Supported D P i j U V) : (j, U, V) ∈ L := by
  classical
  obtain ⟨hS, hU, hV⟩ := h
  have hdk0 : toV2 (P.e i) ≠ 0 := toV2_ne_zero (P.e_ne_zero P.three_le i)
  obtain ⟨t, ht0, ht1, hUt⟩ := sideSet_param P i hU
  obtain ⟨t', ht0', ht1', hVt⟩ := sideSet_param P i hV
  obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := id hS
  obtain ⟨c0, hc0, hcv⟩ := hpar.smul
  have hUV : toV2 (V - U) = ((t' - t) * (toV2 (P.e i)).1, (t' - t) * (toV2 (P.e i)).2) := by
    rw [hUt, hVt]; unfold toV2 ConvPoly.e; ext <;> simp <;> ring
  have htt : 0 < t' - t := by
    have h2 := hcv.symm.trans hUV
    have e1 := congrArg Prod.fst h2
    have e2 := congrArg Prod.snd h2
    simp only at e1 e2
    have : c0 = t' - t := by
      have hn := nsq_pos hdk0
      unfold nsq at hn
      have : (c0 - (t' - t)) * ((toV2 (P.e i)).1 ^ 2 + (toV2 (P.e i)).2 ^ 2) = 0 := by
        linear_combination (toV2 (P.e i)).1 * e1 + (toV2 (P.e i)).2 * e2
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hn.ne'
    linarith
  have htlt : t < 1 := by linarith
  have hT : toV2 (P.v (i + 1) - P.v i) = (1 * (toV2 (P.e i)).1, 1 * (toV2 (P.e i)).2) := by
    unfold ConvPoly.e; ext <;> simp
  have hu : toV2 (U - P.v i) = (t * (toV2 (P.e i)).1, t * (toV2 (P.e i)).2) := by
    rw [hUt]; unfold toV2 ConvPoly.e; ext <;> simp <;> ring
  obtain ⟨⟨j', A, B⟩, he, c1, r, hc1, hr0, hr1, hAB, hAU⟩ := walk_cover hdk0 W hT hu ht0 htlt
  have hj' : TriStep (D.tile j') (toV2 (P.e i)) A B := walkT_mem_step W _ he
  simp only at hAB hAU
  have hjj : j = j' := overlap_eq D hS hj' hc1 htt hr0 hr1 hAB hUV hAU
  subst hjj
  obtain ⟨hUA, hVB⟩ := tri_edges_par_eq _ hS hj'
  rw [← hUA, ← hVB] at he
  exact he

/-- The notion of the print: tile `j` is supported by the side `i` if two distinct vertices of it lie on the side. -/
def SupportedBy (D : RegionDissection N) (P : ConvPoly M) (i : Fin M) (j : Fin N) : Prop :=
  ∃ U V : Plane, Supported D P i j U V

theorem supportedBy_of_two_vertices (D : RegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier) (i : Fin M) (j : Fin N) {k f : Fin 3} (hkf : k ≠ f)
    (hk : (D.tile j).pts k ∈ P.sideSet i) (hf : (D.tile j).pts f ∈ P.sideSet i) : SupportedBy D P i j := by
  rcases supported_of_two_vertices D P hreg i j hkf hk hf with h | h
  exacts [⟨_, _, h⟩, ⟨_, _, h⟩]

/-- **Printed Lemma 4.3 (ii), geometric form.**  If a tile `j0` supported by the side `i` has the angle types `{beta, gamma}` at the two ends of its supported side, every tile supported by the side is a
translate of `j0` (vertices to vertices with the same model label, and carrier to carrier), and the side has length `k a`. -/
theorem lemma43_ii_supported (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) (i : Fin M)
    (hnormal : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      (cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2) ∧ ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) V H')
    {j0 : Fin N} {U0 V0 : Plane} (h0 : Supported D.toRegionDissection P i j0 U0 V0) {a b : Fin 3} (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))
    (ha : TyAt D idx j0 U0 a) (hb : TyAt D idx j0 V0 b) :
    (∀ j U V, Supported D.toRegionDissection P i j U V →
      (∀ k, ∃ k', (D.tile j).pts k' = (D.tile j0).pts k + (U - U0) ∧ idx j k' = idx j0 k) ∧
      (D.tile j).carrier = (fun x => x + (U - U0)) '' (D.tile j0).carrier) ∧
      ∃ m : ℕ, 0 < m ∧ P.side i = m * slen D 0 := by
  classical
  obtain ⟨L, W⟩ := side_walk_exists_poly D.toRegionDissection P hreg i
  have he0 := supported_mem_walk D.toRegionDissection P i W h0
  obtain ⟨hall, hm⟩ := Wk30L44.lemma43_ii_poly_print D P hreg idx hidx hidxA hregc hnc i hnormal W hab ⟨_, he0, ha, hb⟩
  refine ⟨fun j U V hs => ?_, hm⟩
  have he := supported_mem_walk D.toRegionDissection P i W hs
  have hj := hall _ he
  exact ⟨Wk33.translate_of_pair D idx hidx h0.1 hs.1 ha hb hj.1 hj.2, Wk33.translate_carrier D idx hidx h0.1 hs.1 ha hb hj.1 hj.2⟩

/-- **Printed Lemma 4.4 (ii), geometric form** (any supported tile as `Delta`; the print's clause on `Gamma_c` is not needed). -/
theorem lemma44_ii_supported (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hnc : NotComb (slen D 2) (slen D 0) (slen D 1)) (i : Fin M)
    (hnormal : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2)
    {j0 : Fin N} {U0 V0 : Plane} (h0 : Supported D.toRegionDissection P i j0 U0 V0) {a b : Fin 3} (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (ha : TyAt D idx j0 U0 a) (hb : TyAt D idx j0 V0 b) :
    (∀ j U V, Supported D.toRegionDissection P i j U V →
      (∀ k, ∃ k', (D.tile j).pts k' = (D.tile j0).pts k + (U - U0) ∧ idx j k' = idx j0 k) ∧
      (D.tile j).carrier = (fun x => x + (U - U0)) '' (D.tile j0).carrier) ∧
      ∃ m : ℕ, 0 < m ∧ P.side i = m * slen D 2 := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hC : CaseC D idx := ⟨hidx, hidxA, hregc, Wk30L44.notComb_swap hnc⟩
  have hnormv : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1 := by
    intro V hv ⟨t, ht0, ht1, hVt⟩
    exact Wk30L44.edge_normal_counts D P hreg idx hidxA i ht0 ht1 hVt hv (hnormal V hv ⟨t, ht0, ht1, hVt⟩)
  obtain ⟨L, W⟩ := side_walk_exists_poly D.toRegionDissection P hreg i
  have he0 := supported_mem_walk D.toRegionDissection P i W h0
  have hall := labels_c_any D P hreg idx hC i hnormv W hab ⟨_, he0, ha, hb⟩
  refine ⟨fun j U V hs => ?_, ?_⟩
  · have he := supported_mem_walk D.toRegionDissection P i W hs
    have hj := hall _ he
    exact ⟨Wk33.translate_of_pair D idx hidx h0.1 hs.1 ha hb hj.1 hj.2, Wk33.translate_carrier D idx hidx h0.1 hs.1 ha hb hj.1 hj.2⟩
  · cases hL : L with
    | nil => rw [hL] at he0; simp at he0
    | cons e1 L1 =>
      have he1 : e1 ∈ L := by rw [hL]; exact List.mem_cons_self
      exact edge_multiple_c D P hreg idx hC i hnormv W (e0 := e1) (by rw [hL]; rfl) hab (hall _ he1)

end Wk77
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Wk77.edge_step_pair_c_back
#print axioms Erdos634.Draft.LaczFormal.RG.Wk77.supported_mem_walk
#print axioms Erdos634.Draft.LaczFormal.RG.Wk77.lemma43_ii_supported
#print axioms Erdos634.Draft.LaczFormal.RG.Wk77.lemma44_ii_supported
