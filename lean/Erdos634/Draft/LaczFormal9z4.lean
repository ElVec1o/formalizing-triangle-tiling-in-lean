import Erdos634.Draft.LaczFormal9z3
import Erdos634.Draft.LaczFormal9g
import Erdos634.Draft.LaczFormalThm21Final
import Erdos634.Draft.LaczFormalCaseIIINote
import Erdos634.Draft.LaczFormalRG4AngleSum

/-!
# Laczkovich DCG 48 (2012), Theorem 2.2: countably many similarity classes of non-parallelograms with a regular tiling

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012), Thm 2.2 and its proof from Thm 2.1), Beeson, Beeson-Zhang.
Formalization debt, not /goal progress.

Printed Thm 2.2: "The set of those non-similar convex polygons which are not parallelograms and have a regular tiling with congruent triangles is countable."
Lean (`thm22`): there is a countable set `K` of such polygons (`RegPoly`: a strictly convex polygon `ConvPoly M`, not a parallelogram, with a `PolyTiling`
that is `Regular3` = one of the printed alternatives `p = q`, `p = r`, `q = r`) such that every such polygon is similar (`SimSet`: image under a plane map scaling all
distances by a constant `r > 0`) to a member of `K`.  That is the countability of the set of similarity classes (the classes are the fibres of the
similarity relation; `K` is a countable set of representatives).
Proof (as printed, from Thm 2.1 = `RG.theorem21_unconditional`): in each of the cases (ii)-(ix) the side ratios are rational and the polygon angles lie in the countable set
`Theta` (arccos of a rational, integer multiples of it and of `π - arccos`, `(m-2)π/m`, `π/3`, `2π/3`; case (v), (vii) via `poly_angle_sum`; case (iv) via the law
of cosines; cases (ii), (iii) via `cos γ ∈ ℚ` (`Laczkovich9.cos_gamma_rat`)); the polygon is determined up to similarity by those data (`Laczkovich9z3.rebuild`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Graph Erdos634.TilePlacement Erdos634.Laczkovich9z3

namespace Erdos634.Laczkovich9z4

/-- Regular in the sense of the printed definition: at every vertex of the tiling the number of angles `α` equals that of `β`, or `α` that of `γ`, or `β` that of `γ`
(`idx` = angle-preserving correspondence of tile and model vertices). -/
def Regular3 {N : ℕ} (C : CongruentRegionDissection N) : Prop :=
  ∃ idx : Fin N → Equiv.Perm (Fin 3), (∀ i v, angleAt C.model (idx i v) = angleAt (C.tile i) v) ∧
    ∃ a b : Fin 3, a ≠ b ∧ ∀ X, cntR C idx X a = cntR C idx X b

/-- A convex polygon that is not a parallelogram and has a regular tiling with congruent triangles. -/
structure RegPoly where
  M : ℕ
  [inst : NeZero M]
  P : ConvPoly M
  notPara : ¬ (M = 4 ∧ ∀ i : Fin M, P.v i + P.v (i + 2) = P.v (i + 1) + P.v (i + 3))
  tiling : ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ Regular3 T.C

attribute [instance] RegPoly.inst

theorem regular3_pq {N : ℕ} (C : CongruentRegionDissection N) (h : Regular3 C) : ∃ σ : Equiv.Perm (Fin 3), RegularPQ (relabel C σ) := by
  obtain ⟨idx, hA, a, b, hab, hc⟩ := h
  have hperm : ∀ a b : Fin 3, a ≠ b → ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b := by decide
  obtain ⟨σ, h0, h1⟩ := hperm a b hab
  exact ⟨σ, regular_relabel C σ ⟨idx, hA, by rw [h0, h1]; exact hc⟩⟩

/-! ### the countable set of angles -/

/-- angles that occur as interior angles in the cases (ii)-(ix) of Theorem 2.1. -/
def Theta (x : ℝ) : Prop :=
  (∃ r : ℚ, x = Real.arccos r) ∨ (∃ (r : ℚ) (m : ℕ), x = m * (Real.pi - Real.arccos r)) ∨
  (∃ (r : ℚ) (m : ℕ), x = m * Real.arccos r) ∨ (∃ r : ℚ, x = Real.pi - Real.arccos r) ∨
  (∃ m : ℕ, x = ((m - 2 : ℕ) : ℝ) * Real.pi / m) ∨ x = Real.pi / 3 ∨ x = 2 * Real.pi / 3

theorem theta_countable : {x : ℝ | Theta x}.Countable := by
  have hc : (Set.range (fun r : ℚ => Real.arccos r) ∪ Set.range (fun p : ℚ × ℕ => (p.2 : ℝ) * (Real.pi - Real.arccos p.1)) ∪
      Set.range (fun p : ℚ × ℕ => (p.2 : ℝ) * Real.arccos p.1) ∪ Set.range (fun r : ℚ => Real.pi - Real.arccos r) ∪
      Set.range (fun m : ℕ => ((m - 2 : ℕ) : ℝ) * Real.pi / m) ∪ {Real.pi / 3, 2 * Real.pi / 3}).Countable :=
    (((((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _)).union (Set.countable_range _)).union
      (Set.countable_range _)).union ((Set.countable_singleton _).insert _)
  refine hc.mono ?_
  intro x hx
  rcases hx with ⟨r, h⟩ | ⟨r, m, h⟩ | ⟨r, m, h⟩ | ⟨r, h⟩ | ⟨m, h⟩ | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨r, h.symm⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(r, m), h.symm⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(r, m), h.symm⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨r, h.symm⟩))
  · exact Or.inl (Or.inr ⟨m, h.symm⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### side ratios and angles in the cases -/

section cases
variable {M : ℕ} [NeZero M]

theorem ratios_of_rational (P : ConvPoly M) (h : RationalPoly P) : ∀ i, ∃ q : ℚ, P.side i = q * P.side 0 := by
  intro i
  obtain ⟨p, q, hp, hq, e⟩ := h i 0
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨(q : ℚ) / p, ?_⟩
  push_cast
  field_simp
  linarith

theorem ratios_of_equal (P : ConvPoly M) (h : ∀ i, P.side i = P.side 0) : ∀ i, ∃ q : ℚ, P.side i = q * P.side 0 :=
  fun i => ⟨1, by rw [h i]; simp⟩

theorem angle_const (P : ConvPoly M) (x : ℝ) (h : ∀ i, P.angle i = x) : x = ((M - 2 : ℕ) : ℝ) * Real.pi / M := by
  have hs := poly_angle_sum P
  have hconst : ∑ i : Fin M, P.angle i = M * x := by
    rw [Finset.sum_congr rfl (fun i _ => h i)]; simp
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  rw [hconst] at hs
  field_simp
  linarith

theorem theta_const (P : ConvPoly M) (x : ℝ) (h : ∀ i, P.angle i = x) : Theta x := by
  right; right; right; right; left
  exact ⟨M, angle_const P x h⟩

theorem equilateral_angle (P : ConvPoly 3) (h : ∀ i, P.side i = P.side 0) (i : Fin 3) : P.angle i = Real.pi / 3 := by
  have hs : 0 < P.side 0 := Erdos634.Laczkovich9z3.side_pos P 0
  have e3 : ∀ i : Fin 3, i + 1 + 1 = i - 1 := by decide
  have d1 : dist (P.v (i - 1)) (P.v i) = P.side 0 := by
    rw [← h (i - 1)]; unfold ConvPoly.side
    congr 2; simp
  have d2 : dist (P.v (i + 1)) (P.v i) = P.side 0 := by
    rw [dist_comm, ← h i]; rfl
  have d3 : dist (P.v (i - 1)) (P.v (i + 1)) = P.side 0 := by
    rw [dist_comm, ← h (i + 1)]; unfold ConvPoly.side; rw [e3]
  have hl := EuclideanGeometry.law_cos (P.v (i - 1)) (P.v i) (P.v (i + 1))
  rw [d1, d2, d3] at hl
  have hcos : Real.cos (EuclideanGeometry.angle (P.v (i - 1)) (P.v i) (P.v (i + 1))) = 1 / 2 := by
    have : P.side 0 * P.side 0 * (2 * Real.cos (EuclideanGeometry.angle (P.v (i - 1)) (P.v i) (P.v (i + 1))) - 1) = 0 := by
      linear_combination hl
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (mul_pos hs hs).ne'
    · linarith
  unfold ConvPoly.angle cornerAngle
  apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [hcos, Real.cos_pi_div_three]

end cases

/-- the countability data holds in every case of Theorem 2.1 -/
theorem regpoly_good (R : RegPoly) : (∀ i : Fin R.M, ∃ q : ℚ, R.P.side i = q * R.P.side 0) ∧ ∀ i : Fin R.M, Theta (R.P.angle i) := by
  obtain ⟨M, P, hnp, ht⟩ := R
  obtain ⟨N, T, hTP, hreg3⟩ := ht
  obtain ⟨σ, hσ⟩ := regular3_pq T.C hreg3
  let T' : PolyTiling N M := ⟨relabel T.C σ, T.P, T.region_eq⟩
  have hc0 := theorem21_unconditional N M T' hσ
  have hc : Thm21Concl (relabel T.C σ) P := by
    have : Thm21Concl (relabel T.C σ) T.P := hc0
    rw [hTP] at this; exact this
  set C := relabel T.C σ with hC
  have hsumT : angleAt C.model 0 + angleAt C.model 1 + angleAt C.model 2 = Real.pi :=
    C.model.angleAt_sum
  have hp0 : 0 < angleAt C.model 0 := Erdos634.MarchFlank.cornerAngle_pos C.model 0
  have hp1 : 0 < angleAt C.model 1 := Erdos634.MarchFlank.cornerAngle_pos C.model 1
  have hp2 : 0 < angleAt C.model 2 := Erdos634.MarchFlank.cornerAngle_pos C.model 2
  have exk : ∀ i j : Fin M, ∃ k : Fin M, k ≠ i ∧ k ≠ j := by
    intro i j
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin M)) ⊆ {i, j} := by
      intro k _
      by_cases hki : k = i
      · simp [hki]
      · simp [hcon k hki]
    have hc2 := Finset.card_le_card this
    have : (Finset.univ : Finset (Fin M)).card = M := by simp
    have h2 : ({i, j} : Finset (Fin M)).card ≤ 2 := Finset.card_le_two
    have h3 := P.three_le
    omega
  -- the angle `γ` is `arccos` of a rational, when the sines are commensurable
  have hgam : (Comm (Real.sin (angleAt C.model 0)) (Real.sin (angleAt C.model 1)) ∧
      Comm (Real.sin (angleAt C.model 1)) (Real.sin (angleAt C.model 2)) ∧
      Comm (Real.sin (angleAt C.model 0)) (Real.sin (angleAt C.model 2))) →
      ∃ r : ℚ, angleAt C.model 2 = Real.arccos r := by
    intro hsin
    obtain ⟨r, hr⟩ := Laczkovich9.cos_gamma_rat _ _ _ hp0 hp1 hp2 hsumT hsin.2.1 hsin.2.2
    refine ⟨r, ?_⟩
    rw [← hr, Real.arccos_cos hp2.le (by linarith)]
  rcases hc with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact absurd h1.1 hnp
  · obtain ⟨hrat, ⟨i, j, hij, hk, m, n, hi, hj⟩, hsin⟩ := h2
    obtain ⟨r, hr⟩ := hgam hsin
    refine ⟨ratios_of_rational P hrat, fun k => ?_⟩
    have hab : angleAt C.model 0 + angleAt C.model 1 = Real.pi - Real.arccos r := by rw [← hr]; linarith
    by_cases hki : k = i
    · subst hki; rw [hi, hab]; exact Or.inr (Or.inl ⟨r, m, rfl⟩)
    · by_cases hkj : k = j
      · subst hkj; rw [hj, hab]; exact Or.inr (Or.inl ⟨r, n, rfl⟩)
      · rw [hk k hki hkj, hr]; exact Or.inl ⟨r, rfl⟩
  · obtain ⟨hrat, ⟨i, j, hij, hk, m, n, hi, hj⟩, hsin⟩ := h3
    obtain ⟨r, hr⟩ := hgam hsin
    refine ⟨ratios_of_rational P hrat, fun k => ?_⟩
    have hab : angleAt C.model 0 + angleAt C.model 1 = Real.pi - Real.arccos r := by rw [← hr]; linarith
    by_cases hki : k = i
    · subst hki; rw [hi, hr]; exact Or.inr (Or.inr (Or.inl ⟨r, m, rfl⟩))
    · by_cases hkj : k = j
      · subst hkj; rw [hj, hr]; exact Or.inr (Or.inr (Or.inl ⟨r, n, rfl⟩))
      · rw [hk k hki hkj, hab]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩)))
  · obtain ⟨hM3, hside, -, -⟩ := h4
    subst hM3
    exact ⟨ratios_of_equal P hside, fun k => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (equilateral_angle P hside k))))))⟩
  · obtain ⟨k, -, -, hrat, hang, -⟩ := h5
    refine ⟨ratios_of_rational P hrat, fun i => ?_⟩
    have := angle_const P (angleAt C.model 0 + angleAt C.model 1) hang
    rw [hang i, this]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, rfl⟩))))
  · obtain ⟨-, hrat, -, hang, -⟩ := h6
    exact ⟨ratios_of_rational P hrat, fun i => by rw [hang i]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  · obtain ⟨hside, hang, -⟩ := h7
    refine ⟨ratios_of_equal P hside, fun i => ?_⟩
    exact theta_const P (P.angle 0) hang |> fun h => by rw [hang i]; exact h
  · obtain ⟨hrat, -, hang, -⟩ := h8
    refine ⟨ratios_of_rational P hrat, fun i => ?_⟩
    rcases hang i with h | h
    · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · obtain ⟨-, hrat, hang, -⟩ := h9
    exact ⟨ratios_of_rational P hrat, fun i => by rw [hang i]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩

noncomputable def ratioF (R : RegPoly) (i : Fin R.M) : ℚ := Classical.choose ((regpoly_good R).1 i)

theorem ratioF_spec (R : RegPoly) (i : Fin R.M) : R.P.side i = ratioF R i * R.P.side 0 :=
  Classical.choose_spec ((regpoly_good R).1 i)

/-- the data (side ratios, angles) of a polygon -/
noncomputable def dat (R : RegPoly) : List ℚ × List ℝ :=
  (List.ofFn (ratioF R), List.ofFn (fun i : Fin R.M => R.P.angle i))

theorem sim_of_dat (R R' : RegPoly) (h : dat R = dat R') : SimSet R.P.carrier R'.P.carrier := by
  have hlen : R.M = R'.M := by
    have := congrArg (fun d : List ℚ × List ℝ => d.1.length) h
    simpa [dat] using this
  have h1 : List.ofFn (ratioF R) = List.ofFn (ratioF R') := congrArg Prod.fst h
  have h2 : List.ofFn (fun i : Fin R.M => R.P.angle i) = List.ofFn (fun i : Fin R'.M => R'.P.angle i) := congrArg Prod.snd h
  obtain ⟨M, P, hnp, ht⟩ := R
  obtain ⟨M', Q, hnq, htq⟩ := R'
  simp only at hlen
  subst hlen
  have hrat := List.ofFn_injective h1
  have hang := List.ofFn_injective h2
  refine rebuild P Q (fun i => ?_) (fun i => congrFun hang i)
  have a := ratioF_spec ⟨M, P, hnp, ht⟩ i
  have b := ratioF_spec ⟨M, Q, hnq, htq⟩ i
  have c := congrFun hrat i
  simp only at a b
  rw [a, b, c]; ring

/-- **Laczkovich, DCG 48 (2012), Theorem 2.2.**  There is a countable set `K` of convex polygons, none a parallelogram, each with a regular tiling by congruent
triangles, such that every convex non-parallelogram with a regular tiling by congruent triangles is similar to a member of `K`
(equivalently: the set of similarity classes of such polygons is countable). -/
theorem thm22 : ∃ K : Set RegPoly, K.Countable ∧ ∀ R : RegPoly, ∃ R' ∈ K, SimSet R.P.carrier R'.P.carrier := by
  have hsub : Set.range dat ⊆ Set.range (fun p : List ℚ × List ↥{x : ℝ | Theta x} => (p.1, p.2.map Subtype.val)) := by
    rintro _ ⟨R, rfl⟩
    refine ⟨(List.ofFn (ratioF R), List.ofFn (fun i : Fin R.M => (⟨R.P.angle i, (regpoly_good R).2 i⟩ : ↥{x : ℝ | Theta x}))), ?_⟩
    simp [dat, List.map_ofFn]
    rfl
  haveI hcT : Countable ↥{x : ℝ | Theta x} := theta_countable.to_subtype
  have hcnt : (Set.range dat).Countable := (Set.countable_range _).mono hsub
  haveI : Countable (Set.range dat) := hcnt.to_subtype
  refine ⟨Set.range (fun v : Set.range dat => Classical.choose v.2), Set.countable_range _, fun R => ?_⟩
  let v : Set.range dat := ⟨dat R, R, rfl⟩
  refine ⟨Classical.choose v.2, ⟨v, rfl⟩, ?_⟩
  exact sim_of_dat R _ (Classical.choose_spec v.2).symm

end Erdos634.Laczkovich9z4

#print axioms Erdos634.Laczkovich9z4.thm22
