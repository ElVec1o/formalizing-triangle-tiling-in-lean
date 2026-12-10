import Erdos634.Draft.Wk49C
import Erdos634.Draft.Wk49A2
import Erdos634.Draft.Wk48E

/-!
# Wk49D: the base case of DCG 19 Lemma 7 (alternating classes), `BaseHyp'`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7 and Lemma 6.
* `dual1`, `dual2`, `frame_dual`: the dual frame of two independent plane vectors `e, f`.
* `CC_eq_para`: a grid cell is the parallelogram `paraSet`.
* `trapDec_biUnion`: gluing a finite family of `TrapDec` sets with pairwise disjoint interiors (`4 * #S` pieces).
* `base_hyp`: for `0 < gamma`, `0 < delta`, `gamma + delta = pi` and every admissible polygon with `cycE cl = 0`, the region of the polygon is decomposed into trapezoids.
  This is the print's base case ("all sides in two directions; the polygon is a union of parallelograms; Lemma 6").
* `BaseHyp'`: `Wk48E.BaseHyp` restated with the standing hypotheses (`Wk48E.BaseHyp gamma delta` has none and quantifies over ALL reals, so it is not the statement that is true);
  `RedHyp'` and `lemma7_of_hyps'` are the corresponding restatement of the reduction.
-/

namespace Erdos634.Draft.Wk49

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.LaczFormal4E

noncomputable def dual1 (e f : Plane) : Plane := !₂[f 1 / crs e f, -(f 0) / crs e f]
noncomputable def dual2 (e f : Plane) : Plane := !₂[-(e 1) / crs e f, e 0 / crs e f]

theorem dual1_inner (e f z : Plane) : ⟪dual1 e f, z⟫ = crs z f / crs e f := by
  rw [inner_eq]; simp [dual1, crs]; ring

theorem dual2_inner (e f z : Plane) : ⟪dual2 e f, z⟫ = crs e z / crs e f := by
  rw [inner_eq]; simp [dual2, crs]; ring

theorem crs_self (a : Plane) : crs a a = 0 := by unfold crs; ring

theorem frame_dual {e f : Plane} (hD : crs e f ≠ 0) : Frame (dual1 e f) (dual2 e f) e f ∧
    ∀ z, z = ⟪dual1 e f, z⟫ • e + ⟪dual2 e f, z⟫ • f := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [dual1_inner]; exact div_self hD
  · rw [dual1_inner, crs_self, zero_div]
  · rw [dual2_inner, crs_self, zero_div]
  · rw [dual2_inner]; exact div_self hD
  · intro z
    rw [dual1_inner, dual2_inner]
    have key : crs e f • z = crs z f • e + crs e z • f := by
      ext i; fin_cases i <;> simp [crs] <;> ring
    calc z = (crs e f)⁻¹ • (crs e f • z) := by rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
      _ = (crs z f / crs e f) • e + (crs e z / crs e f) • f := by
        rw [key, smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]

theorem CC_eq_para {m1 m2 e f : Plane} (F : Frame m1 m2 e f) (dec : ∀ z, z = ⟪m1, z⟫ • e + ⟪m2, z⟫ • f)
    {a a' b b' : ℝ} (ha : a < a') (hb : b < b') :
    CC m1 m2 a a' b b' = Wk38.paraSet (a • e + b • f) ((a' - a) • e) ((b' - b) • f) := by
  ext z
  constructor
  · rintro ⟨z1, z2, z3, z4⟩
    obtain ⟨x, hx⟩ : ∃ x, x = ⟪m1, z⟫ := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = ⟪m2, z⟫ := ⟨_, rfl⟩
    have hz := dec z
    rw [← hx, ← hy] at hz
    rw [← hx] at z1 z2
    rw [← hy] at z3 z4
    have ha' : 0 < a' - a := sub_pos.2 ha
    have hb' : 0 < b' - b := sub_pos.2 hb
    refine ⟨(x - a) / (a' - a), (y - b) / (b' - b), div_nonneg (by linarith) ha'.le,
      (div_le_one ha').2 (by linarith), div_nonneg (by linarith) hb'.le, (div_le_one hb').2 (by linarith), ?_⟩
    have e1 : ((x - a) / (a' - a)) • ((a' - a) • e) = (x - a) • e := by
      rw [smul_smul, div_mul_cancel₀ _ ha'.ne']
    have e2 : ((y - b) / (b' - b)) • ((b' - b) • f) = (y - b) • f := by
      rw [smul_smul, div_mul_cancel₀ _ hb'.ne']
    rw [e1, e2, hz]
    module
  · rintro ⟨s, t, s0, s1, t0, t1, rfl⟩
    simp only [CC, Set.mem_setOf_eq, inner_add_right, inner_smul_right, F.h11, F.h12, F.h21, F.h22, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem trapDec_biUnion {γ δ : ℝ} {ι : Type*} (S : Finset ι) (cell : ι → Set Plane)
    (h4 : ∀ c ∈ S, TrapDec γ δ (cell c) 4)
    (hd : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → Disjoint (interior (cell c)) (interior (cell c'))) :
    TrapDec γ δ (⋃ c ∈ S, cell c) (4 * S.card) := by
  classical
  choose! F hF using h4
  refine ⟨S.biUnion F, ?_, ?_, ?_, ?_⟩
  · calc (S.biUnion F).card ≤ ∑ c ∈ S, (F c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S, 4 := Finset.sum_le_sum fun c hc => (hF c hc).1
      _ = 4 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro T hT
    obtain ⟨c, hc, hTc⟩ := Finset.mem_biUnion.1 hT
    exact (hF c hc).2.1 T hTc
  · ext z
    constructor
    · rintro ⟨T, hT, hz⟩
      obtain ⟨c, hc, hTc⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hT)
      have : T ⊆ cell c := (hF c hc).2.2.1 ▸ Set.subset_sUnion_of_mem (Finset.mem_coe.2 hTc)
      exact Set.mem_biUnion hc (this hz)
    · intro hz
      obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 hz
      rw [← (hF c hc).2.2.1] at hzc
      obtain ⟨T, hT, hzT⟩ := hzc
      exact ⟨T, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_coe.1 hT⟩), hzT⟩
  · intro T hT T' hT' hne
    obtain ⟨c, hc, hTc⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨c', hc', hTc'⟩ := Finset.mem_biUnion.1 hT'
    by_cases hcc : c = c'
    · subst hcc
      exact (hF c hc).2.2.2 T hTc T' hTc' hne
    · have s1 : T ⊆ cell c := (hF c hc).2.2.1 ▸ Set.subset_sUnion_of_mem (Finset.mem_coe.2 hTc)
      have s2 : T' ⊆ cell c' := (hF c' hc').2.2.1 ▸ Set.subset_sUnion_of_mem (Finset.mem_coe.2 hTc')
      exact (hd c hc c' hc' hcc).mono (interior_mono s1) (interior_mono s2)

theorem hH_of_sides {N : ℕ} [NeZero N] {v : Fin N → Plane} {e f : Plane} (hD : crs e f ≠ 0)
    (hs : ∀ i : Fin N, crs (v (i + 1) - v i) e = 0 ∨ crs (v (i + 1) - v i) f = 0) :
    ∀ i, ⟪dual1 e f, v (i + 1)⟫ = ⟪dual1 e f, v i⟫ ∨ ⟪dual2 e f, v (i + 1)⟫ = ⟪dual2 e f, v i⟫ := by
  intro i
  rcases hs i with h | h
  · right
    rw [dual2_inner, dual2_inner]
    congr 1
    unfold crs at h ⊢
    simp only [PiLp.sub_apply] at h
    linarith
  · left
    rw [dual1_inner, dual1_inner]
    congr 1
    unfold crs at h ⊢
    simp only [PiLp.sub_apply] at h
    linarith

/-- **Base case of DCG 19 Lemma 7**: an admissible polygon whose class sequence alternates is decomposed into trapezoids. -/
theorem base_hyp {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) (A : PolyA γ δ) (h0 : cycE A.cl = 0) :
    ∃ k, TrapDec γ δ (loopRegion A.P) k := by
  obtain ⟨e, f, he, hf, hD, hang, hs⟩ := two_dirs hγ hδ hsum A h0
  obtain ⟨F, dec⟩ := frame_dual hD
  have hH := hH_of_sides hD hs
  have hreg : loopRegion A.P = ⋃ c ∈ goodCells A.P.v (dual1 e f) (dual2 e f),
      CC (dual1 e f) (dual2 e f) c.1.1 c.1.2 c.2.1 c.2.2 := region_eq_cells F hH
  have hm1 : dual1 e f ≠ 0 := by
    intro h; have := F.h11; rw [h] at this; simp at this
  have hm2 : dual2 e f ≠ 0 := by
    intro h; have := F.h22; rw [h] at this; simp at this
  rw [hreg]
  refine ⟨_, trapDec_biUnion _ _ ?_ ?_⟩
  · intro c hc
    obtain ⟨hA, hB, _⟩ := mem_goodCells.1 hc
    rw [CC_eq_para F dec hA.2.2.1 hB.2.2.1]
    have ha : 0 < c.1.2 - c.1.1 := sub_pos.2 hA.2.2.1
    have hb : 0 < c.2.2 - c.2.1 := sub_pos.2 hB.2.2.1
    refine Wk38.lemma6 hγ hδ hsum (smul_ne_zero ha.ne' he) (smul_ne_zero hb.ne' hf) ?_
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ha, InnerProductGeometry.angle_smul_right_of_pos _ _ hb]
    exact hang
  · intro c hc c' hc' hne
    obtain ⟨hA, hB, _⟩ := mem_goodCells.1 hc
    obtain ⟨hA', hB', _⟩ := mem_goodCells.1 hc'
    refine CC_disjoint hm1 hm2 hA hA' hB hB' ?_
    intro h
    apply hne
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2)

/-- the standing hypotheses of the print's Lemmas 6-8 -/
def Std (γ δ : ℝ) : Prop := 0 < γ ∧ 0 < δ ∧ γ + δ = Real.pi ∧ γ ≠ Real.pi / 2

/-- `Wk48E.BaseHyp` with the standing hypotheses -/
def BaseHyp' (γ δ : ℝ) : Prop :=
  Std γ δ → ∀ A : PolyA γ δ, cycE A.cl = 0 → ∃ k, TrapDec γ δ (loopRegion A.P) k

/-- `Wk48E.RedHyp` with the standing hypotheses -/
def RedHyp' (γ δ : ℝ) : Prop :=
  Std γ δ → ∀ (A : PolyA γ δ) (y : Bool) (t : List Bool), A.cl.IsRotated (false :: true :: y :: t) →
    ∃ m, 1 ≤ m ∧ ∃ A' : PolyA γ δ, A'.cl.IsRotated (blk false m ++ (y :: t)) ∧
      ((∃ k, TrapDec γ δ (loopRegion A'.P) k) → ∃ k, TrapDec γ δ (loopRegion A.P) k)

theorem baseHyp' (γ δ : ℝ) : BaseHyp' γ δ := fun ⟨hγ, hδ, hsum, _⟩ A h0 => base_hyp hγ hδ hsum A h0

/-- **Lemma 7 from `RedHyp'` alone**: the base case is proved (`baseHyp'`); only the reduction step remains. -/
theorem lemma7_of_red {γ δ : ℝ} (hR : RedHyp' γ δ) : Lemma7Stmt γ δ := by
  intro hγ hδ hsum hne A
  have hS : Std γ δ := ⟨hγ, hδ, hsum, hne⟩
  have := lemma7_skeleton (X := PolyA γ δ) PolyA.cl (fun A => ∃ k, TrapDec γ δ (loopRegion A.P) k)
    (fun A y t h => by
      obtain ⟨m, hm, A', h', hg⟩ := hR hS A y t h
      exact ⟨m, hm, A', h', hg⟩)
    (fun A _ h0 => baseHyp' γ δ hS A h0) A A.bal
  exact this

end Erdos634.Draft.Wk49
