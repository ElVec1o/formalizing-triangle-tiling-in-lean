import Erdos634.Draft.LaczFormal9z5
import Erdos634.Draft.LaczFormal9z4
import Erdos634.Draft.LaczFormalRG6IVcSmall
import Erdos634.Draft.LaczFormalIIcIsoWitM

/-!
# Laczkovich DCG 48 (2012): the spectrum `c(A)`, Theorem 3.1 (parallelogram, "if"), Theorem 3.4 (i) modulo the printed "only if" of Theorem 3.1; Thm 2.1 (i) existence

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012), Thm 3.1, Thm 3.4; Discrete Math. 140 (1995)), Beeson, Beeson-Zhang, Niven (via Mathlib).
Formalization debt, not /goal progress.

Definitions.  For `P : ConvPoly M`, `Spec P` is the set of angle triples (as multisets `{γ, α, β}`, i.e. up to order) `t` such that `P` can be dissected into congruent
triangles whose angles are `t` (some `PolyTiling N M` of `P`; any tiling, regular or not).  `c(A) = ∞` is `(Spec P).Infinite` (the cardinal is `Cardinal.mk (Spec P)`).
Printed Thm 3.1: `c(A) = ∞` iff `A` is (i) a regular triangle, (ii) a parallelogram, (iii) rational with `N-2` angles `δ`, `cos δ ∈ ℚ`, and the other two integer multiples of `π - δ`.
PROVED here: (ii) "if" (`thm31_para_if`: every parallelogram has an infinite spectrum), from the `p × 1` grid tilings (`para_tiling`).
NOT proved (named gaps): "if" for (i) (needs DM 140 Thm 3.1 + Lemma 3.2 and a scaling of dissections), "if" for (iii) (printed proof: decomposition into rational symmetric trapezoids,
Lemma 8 of Laczkovich DCG 19, not formalized), and the whole "only if" (printed proof: DCG 19 Theorem 4, `s_2(A) ≤ c n^6`, not formalized).
Thm 3.4 (i) (`c(R_N) < ∞` for `N ≠ 3, 4, 6`) is the printed corollary of the "only if": `thm34i_of_thm31` proves it from the hypothesis `Thm31OnlyIf` (a printed theorem, taken as hypothesis),
the remaining content (`R_N` satisfies none of (i)-(iii)) is proved, via Niven (`cos_two_pi_div`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Graph Erdos634.TilePlacement
  Erdos634.CertCoord Erdos634.Laczkovich9z3

namespace Erdos634.Laczkovich9z6

/-- the shape (unordered angle triple) of the tile of a dissection -/
noncomputable def shape {N : ℕ} (C : CongruentRegionDissection N) : Multiset ℝ :=
  angleAt C.model 2 ::ₘ angleAt C.model 0 ::ₘ {angleAt C.model 1}

/-- **the spectrum** of a convex polygon: shapes of congruent triangles dissecting it -/
def Spec {M : ℕ} [NeZero M] (P : ConvPoly M) : Set (Multiset ℝ) :=
  {t | ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ t = shape T.C}

/-- `c(P)`, the cardinality of the spectrum. -/
noncomputable def cSpec {M : ℕ} [NeZero M] (P : ConvPoly M) : Cardinal := Cardinal.mk (Spec P)

/-! ### the three families of Theorem 3.1 -/

/-- (i) regular triangle -/
def RegTri {M : ℕ} [NeZero M] (P : ConvPoly M) : Prop := M = 3 ∧ ∀ i, P.side i = P.side 0
/-- (ii) parallelogram -/
def IsPara {M : ℕ} [NeZero M] (P : ConvPoly M) : Prop := M = 4 ∧ ∀ i : Fin M, P.v i + P.v (i + 2) = P.v (i + 1) + P.v (i + 3)
/-- (iii) rational, `N-2` angles `δ` with `cos δ` rational, the other two integer multiples of `π - δ`. -/
def Cond3 {M : ℕ} [NeZero M] (P : ConvPoly M) : Prop :=
  RationalPoly P ∧ ∃ δ : ℝ, (∃ r : ℚ, Real.cos δ = r) ∧ ∃ i j : Fin M, i ≠ j ∧ (∀ k, k ≠ i → k ≠ j → P.angle k = δ) ∧
    ∃ m n : ℕ, P.angle i = m * (Real.pi - δ) ∧ P.angle j = n * (Real.pi - δ)

/-- **Printed Thm 3.1.**  (Statement; only the parts listed in the module header are proved.) -/
def Thm31 : Prop := ∀ (M : ℕ) [NeZero M] (P : ConvPoly M), (Spec P).Infinite ↔ (RegTri P ∨ IsPara P ∨ Cond3 P)

/-- the "only if" half of Thm 3.1 (printed proof: DCG 19 Theorem 4 and Thm 2.1). -/
def Thm31OnlyIf : Prop := ∀ (M : ℕ) [NeZero M] (P : ConvPoly M), (Spec P).Infinite → (RegTri P ∨ IsPara P ∨ Cond3 P)

/-! ### Theorem 3.1 (ii), "if": a parallelogram has an infinite spectrum -/

theorem sin_pos_of_model {N : ℕ} (C : CongruentRegionDissection N) (w : Fin 3) : 0 < Real.sin (angleAt C.model w) := by
  have hsum : angleAt C.model 0 + angleAt C.model 1 + angleAt C.model 2 = Real.pi := C.model.angleAt_sum
  have h0 : 0 < angleAt C.model 0 := Erdos634.MarchFlank.cornerAngle_pos C.model 0
  have h1 : 0 < angleAt C.model 1 := Erdos634.MarchFlank.cornerAngle_pos C.model 1
  have h2 : 0 < angleAt C.model 2 := Erdos634.MarchFlank.cornerAngle_pos C.model 2
  have hw : ∀ w : Fin 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
  rcases hw w with rfl | rfl | rfl
  · exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  · exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  · exact Real.sin_pos_of_pos_of_lt_pi h2 (by linarith)

theorem thm31_para_if (P : ConvPoly 4) (hpg : P.v 0 + P.v 2 = P.v 1 + P.v 3) : (Spec P).Infinite := by
  -- the tilings `T n` of the `(n+1) × 1` grid
  choose T hT using fun n : ℕ => Erdos634.Laczkovich9z5.para_tiling P hpg (n + 1) 1 n.succ_pos one_pos
  have hU : 0 < dist (P.v 0) (P.v 1) := Erdos634.Laczkovich9z3.side_pos P 0
  have hW : 0 < dist (P.v 0) (P.v 3) := by
    have := Erdos634.Laczkovich9z3.side_pos P 3
    have e : (3 : Fin 4) + 1 = 0 := by decide
    unfold ConvPoly.side at this
    rw [e, dist_comm] at this; exact this
  -- sin α / sin β for the tile `T n`
  have hratio : ∀ n : ℕ, Real.sin (angleAt (T n).C.model 0) / Real.sin (angleAt (T n).C.model 1) =
      (dist (P.v 0) (P.v 3) / dist (P.v 0) (P.v 1)) * (n + 1) := by
    intro n
    obtain ⟨-, -, h0, h1, -⟩ := hT n
    have e : Real.sin (angleAt (T n).C.model 0) / Real.sin (angleAt (T n).C.model 1) = slen (T n).C 0 / slen (T n).C 1 :=
      sin_ratio_eq (T n).C
    rw [e, h0, h1]
    push_cast
    field_simp
  have hγ : ∀ n : ℕ, angleAt (T n).C.model 2 = P.angle 0 := fun n => (hT n).2.2.2.2
  have hmem : ∀ n : ℕ, shape (T n).C ∈ Spec P := fun n => ⟨_, T n, (hT n).1, rfl⟩
  -- two tiles with the same shape: `(n+1)(m+1) κ² = 1` or `n = m`
  set κ : ℝ := dist (P.v 0) (P.v 3) / dist (P.v 0) (P.v 1) with hκ
  have hκpos : 0 < κ := by positivity
  have key : ∀ n m : ℕ, shape (T n).C = shape (T m).C → n = m ∨ ((n : ℝ) + 1) * ((m : ℝ) + 1) * κ ^ 2 = 1 := by
    intro n m h
    unfold shape at h
    rw [hγ n, hγ m, Multiset.cons_inj_right] at h
    have hsm0 := sin_pos_of_model (T m).C 0
    have hsm1 := sin_pos_of_model (T m).C 1
    rw [Multiset.cons_eq_cons] at h
    rcases h with ⟨ha, hb⟩ | ⟨hne, cs, h1, h2⟩
    · left
      have hb' : angleAt (T n).C.model 1 = angleAt (T m).C.model 1 := Multiset.singleton_inj.mp hb
      have e : κ * ((n : ℝ) + 1) = κ * ((m : ℝ) + 1) := by
        rw [← hratio n, ← hratio m, ha, hb']
      have := mul_left_cancel₀ hκpos.ne' e
      exact_mod_cast (by linarith : (n : ℝ) = m)
    · right
      have hc : cs = 0 := by
        have := congrArg Multiset.card h1
        simp only [Multiset.card_singleton, Multiset.card_cons] at this
        exact Multiset.card_eq_zero.mp (by omega)
      subst hc
      have e1 : angleAt (T n).C.model 1 = angleAt (T m).C.model 0 := by
        have : ({angleAt (T n).C.model 1} : Multiset ℝ) = {angleAt (T m).C.model 0} := by simpa using h1
        exact Multiset.singleton_inj.mp this
      have e2 : angleAt (T m).C.model 1 = angleAt (T n).C.model 0 := by
        have : ({angleAt (T m).C.model 1} : Multiset ℝ) = {angleAt (T n).C.model 0} := by simpa using h2
        exact Multiset.singleton_inj.mp this
      have hs : Real.sin (angleAt (T m).C.model 0) / Real.sin (angleAt (T m).C.model 1) = κ * ((m : ℝ) + 1) := hratio m
      have hs' := hratio n
      rw [← e2, e1] at hs'
      have hprod : (κ * ((m : ℝ) + 1)) * (κ * ((n : ℝ) + 1)) = 1 := by
        rw [← hs, ← hs']; field_simp
      linear_combination hprod
  -- infinitely many shapes
  by_contra hfin
  rw [Set.not_infinite] at hfin
  haveI : Finite (Spec P) := hfin.to_subtype
  let f : ℕ → Spec P := fun n => ⟨shape (T n).C, hmem n⟩
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {s}).Infinite := Set.infinite_coe_iff.mp hs
  obtain ⟨n1, h1⟩ := hinf.nonempty
  obtain ⟨n2, h2⟩ := (hinf.diff (Set.finite_singleton n1)).nonempty
  obtain ⟨n3, h3⟩ := ((hinf.diff (Set.finite_singleton n1)).diff (Set.finite_singleton n2)).nonempty
  simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_preimage] at h1 h2 h3
  have s12 : shape (T n1).C = shape (T n2).C := congrArg Subtype.val (h1.trans h2.1.symm)
  have s13 : shape (T n1).C = shape (T n3).C := congrArg Subtype.val (h1.trans h3.1.1.symm)
  rcases key n1 n2 s12 with e12 | e12
  · exact h2.2 e12.symm
  rcases key n1 n3 s13 with e13 | e13
  · exact h3.1.2 e13.symm
  have hp : 0 < ((n1 : ℝ) + 1) * κ ^ 2 := by positivity
  have : ((n2 : ℝ) + 1) = n3 + 1 := by
    have e : ((n1 : ℝ) + 1) * κ ^ 2 * ((n2 : ℝ) + 1) = ((n1 : ℝ) + 1) * κ ^ 2 * ((n3 : ℝ) + 1) := by
      linarith [e12, e13]
    exact mul_left_cancel₀ hp.ne' e
  have hn23 : n2 = n3 := by exact_mod_cast (by linarith : (n2 : ℝ) = n3)
  exact h3.2 hn23.symm

/-- non-vacuity: the unit square is a parallelogram, so its spectrum is infinite. -/
theorem thm31_square : (Spec (rectPoly 1 1 one_pos one_pos)).Infinite := by
  apply thm31_para_if
  show mkPt 0 0 + mkPt 1 1 = mkPt 1 0 + mkPt 0 1
  ext k; fin_cases k <;> simp [mkPt]

/-! ### Theorem 2.1 (i), existence for every parallelogram, in the printed form of `Concl1` -/

theorem thm21_exist_i (P : ConvPoly 4) (hpg : P.v 0 + P.v 2 = P.v 1 + P.v 3) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ T : PolyTiling (p * q * 2) 4, T.P = P ∧ RegularPQ T.C ∧ Concl1 T.C T.P := by
  obtain ⟨T, hTP, hreg, h0, h1, hang⟩ := Erdos634.Laczkovich9z5.para_tiling P hpg p q hp hq
  refine ⟨T, hTP, hreg, ?_⟩
  rw [hTP]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hU : 0 < dist (P.v 0) (P.v 1) := Erdos634.Laczkovich9z3.side_pos P 0
  have hW : 0 < dist (P.v 0) (P.v 3) := by
    have := Erdos634.Laczkovich9z3.side_pos P 3
    have e : (3 : Fin 4) + 1 = 0 := by decide
    unfold ConvPoly.side at this
    rw [e, dist_comm] at this; exact this
  refine ⟨⟨rfl, ?_⟩, ⟨0, hang.symm⟩, Or.inr ⟨(q : ℚ) / p, ?_⟩⟩
  · intro i
    have h2 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h2 i with rfl | rfl | rfl | rfl
    · exact hpg
    · show P.v 1 + P.v 3 = P.v 2 + P.v 0
      rw [add_comm (P.v 2), hpg, add_comm]
    · show P.v 2 + P.v 0 = P.v 3 + P.v 1
      rw [add_comm (P.v 2), hpg, add_comm]
    · show P.v 3 + P.v 1 = P.v 0 + P.v 2
      rw [add_comm (P.v 3), ← hpg, add_comm]
  · have e : Real.sin (angleAt T.C.model 0) / Real.sin (angleAt T.C.model 1) = slen T.C 0 / slen T.C 1 := sin_ratio_eq T.C
    rw [e, h0, h1]
    have hs1 : P.side 1 = dist (P.v 0) (P.v 3) := by
      unfold ConvPoly.side
      have : P.v 1 - P.v 2 = P.v 0 - P.v 3 := by
        have h2 : P.v 2 = P.v 1 + P.v 3 - P.v 0 := by rw [← hpg]; abel
        rw [h2]; abel
      rw [dist_eq_norm, dist_eq_norm]
      show ‖P.v 1 - P.v 2‖ = ‖P.v 0 - P.v 3‖
      rw [this]
    have hs0 : P.side 0 = dist (P.v 0) (P.v 1) := rfl
    rw [hs1, hs0]
    push_cast
    field_simp

/-! ### Theorem 3.4 (i) from the printed "only if" of Theorem 3.1 -/

/-- the regular `N`-gon `R_N`: all sides equal, all angles equal. -/
def RegNgon {M : ℕ} [NeZero M] (P : ConvPoly M) : Prop := (∀ i, P.side i = P.side 0) ∧ ∀ i, P.angle i = P.angle 0

/-- **Printed Thm 3.4 (i)**: for `N ≠ 3, 4, 6`, `c(R_N) < ∞`. -/
def Thm34i : Prop := ∀ (N : ℕ) [NeZero N], N ≠ 3 → N ≠ 4 → N ≠ 6 → ∀ P : ConvPoly N, RegNgon P → (Spec P).Finite

theorem regNgon_oct : RegNgon Erdos634.Draft.LaczFormal.IsoWit.oct := by
  have h := Erdos634.Draft.LaczFormal.IsoWit.lemma63_one_iso_octagon
  exact ⟨h.1, h.2.1⟩

/-- **Theorem 3.4 (i), from the printed "only if" of Theorem 3.1 (taken as hypothesis `Thm31OnlyIf`).**  What is proved here: a regular `N`-gon, `N ∉ {3, 4, 6}`, is none of
(i) a regular triangle, (ii) a parallelogram, (iii) the rational polygons with `N-2` angles `δ`, `cos δ ∈ ℚ` (Niven, via `Laczkovich9.cos_two_pi_div`). -/
theorem thm34i_of_thm31 (hT : Thm31OnlyIf) : Thm34i := by
  intro N _ h3 h4 h6 P hP
  by_contra hinf
  rcases hT N P hinf with ⟨e3, -⟩ | ⟨e4, -⟩ | ⟨-, δ, ⟨r, hr⟩, i, j, hij, hk, m, n, hi, hj⟩
  · exact h3 e3
  · exact h4 e4
  · have hN3 := P.three_le
    have exk : ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
      by_contra hcon
      push Not at hcon
      have : (Finset.univ : Finset (Fin N)) ⊆ {i, j} := by
        intro k _
        by_cases hki : k = i
        · simp [hki]
        · simp [hcon k hki]
      have hc2 := Finset.card_le_card this
      have : (Finset.univ : Finset (Fin N)).card = N := by simp
      have h2 : ({i, j} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨k, hki, hkj⟩ := exk
    have hδ : δ = P.angle 0 := by rw [← hk k hki hkj]; exact (hP.2 k)
    have hx := Erdos634.Laczkovich9z4.angle_const P (P.angle 0) (fun i => hP.2 i)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hcast : (((N - 2 : ℕ) : ℝ)) = (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hpi : 2 * Real.pi / N = Real.pi - P.angle 0 := by
      rw [hx, hcast]; field_simp; ring
    have hcos : Real.cos (2 * Real.pi / N) = -(r : ℝ) := by
      rw [hpi, Real.cos_pi_sub, ← hδ, hr]
    rcases Erdos634.Laczkovich9.cos_two_pi_div N hN3 ⟨-r, by rw [hcos]; push_cast; ring⟩ with e | e | e
    · exact h3 e
    · exact h4 e
    · exact h6 e

end Erdos634.Laczkovich9z6

#print axioms Erdos634.Laczkovich9z6.thm31_para_if
#print axioms Erdos634.Laczkovich9z6.thm21_exist_i
#print axioms Erdos634.Laczkovich9z6.thm34i_of_thm31
#print axioms Erdos634.Laczkovich9z6.regNgon_oct
#print axioms Erdos634.Laczkovich9z6.thm31_square

