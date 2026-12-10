import Erdos634.Draft.Wk79C
import Erdos634.Draft.Wk66J
import Erdos634.Draft.Wk57A
import Erdos634.Draft.Wk45G

/-!
# Wk79D: DCG 19 Proposition 1 (`s(A) = ∞`) and Combinatorica 1990 Corollary 15 (`s(A) ≤ ℵ₀`)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich,
*Tilings of polygons with similar triangles, II*, Discrete Comput. Geom. 19 (1998) 411-425, Proposition 1;
*Tilings of polygons with similar triangles*, Combinatorica 10 (1990), Theorem 14 and Corollary 15.

Print (DCG 19, p. 412): "If a polygon A can be decomposed into finitely many similar symmetric trapezoids, then s(A) = ∞",
with the convention (p. 412) that `s(A) = ∞` means `s(A) = ℵ₀`, using `s(A) ≤ ℵ₀` from the 1990 paper, Corollary 15.
* `small_angle`: for every `ε > 0` there is a dissection of `A` into triangles similar to one triangle having an angle `< ε`.
* `prop1_infinite`: `SimTrapDec A → (sA A).Infinite`.
* `cor15_loop`, `cor15_convex`: `s(A)` is countable for every simple polygon / convex polygon.
* `prop1_printed`: for a polygon `A = loopRegion P`, `s(A) = ℵ₀`.
`sA R` (`Wk66J`) is the set of similarity classes (multisets of the three angles divided by `π`) of all dissections of `R`
into similar triangles, of any sizes and any number.
-/

namespace Erdos634.Draft.Wk79

open scoped Classical Cardinal
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.Wk38 Erdos634.Draft.Wk56
open Erdos634.Draft.LaczFormal.RG Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Draft.Wk53 (AllTriples)
open Erdos634.Draft.Wk66 (sA simClass)
open Erdos634.Laczkovich.L1990A (lcot)

/-- **the quantitative core of Proposition 1**: `A` has dissections into similar triangles with arbitrarily small angle -/
theorem small_angle {A : Set Plane} (hA : SimTrapDec A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (D : SimRD N), D.region = A ∧ D.model.angleAt 1 < ε := by
  obtain ⟨c, b, h, 𝔽, hh, hb, ha, h𝔽, hU, hdis⟩ := hA
  have M : Model c b h := ⟨hh, hb, ha⟩
  set e := min ε Real.pi with he
  have he0 : 0 < e := lt_min hε Real.pi_pos
  have heπ : e ≤ Real.pi := min_le_right _ _
  have hcos : Real.cos e < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := e) le_rfl heπ he0
    rwa [Real.cos_zero] at this
  set δ := 1 - Real.cos e with hδ
  have hδ0 : 0 < δ := by linarith
  have hK : 0 < 1 + c ^ 2 := by positivity
  set η := min (min 1 (b / (4 * (|c| + 1)))) (min (b ^ 2 / (4 * (1 + c ^ 2))) (δ * b ^ 2 / (4 * (1 + c ^ 2)))) with hη
  have hη0 : 0 < η := by
    refine lt_min (lt_min one_pos (div_pos hb (by positivity))) (lt_min ?_ ?_)
    · exact div_pos (by positivity) (by positivity)
    · exact div_pos (by positivity) (by positivity)
  obtain ⟨n, hn, hsmall⟩ := dd_small M hη0
  set d := dd c b h n with hd
  have hd0 : 0 < d := dd_pos M hn
  have h1 : d < 1 := lt_of_lt_of_le hsmall ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : d < b / (4 * (|c| + 1)) := lt_of_lt_of_le hsmall ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : d < b ^ 2 / (4 * (1 + c ^ 2)) := lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : d < δ * b ^ 2 / (4 * (1 + c ^ 2)) := lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_right _ _))
  have hdd : d ^ 2 ≤ d := by nlinarith
  have htop : b / 2 ≤ b - 2 * d * c := by
    have k : 4 * (|c| + 1) * d < b := by
      rw [lt_div_iff₀ (by positivity)] at h2; linarith
    have : d * c ≤ d * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hd0.le
    nlinarith [abs_nonneg c]
  have hsplit : 4 * (d ^ 2 * (1 + c ^ 2)) ≤ b ^ 2 := by
    rw [lt_div_iff₀ (by positivity)] at h3
    have := mul_le_mul_of_nonneg_right hdd hK.le
    linarith
  obtain ⟨p, H⟩ := split_exists c b d hd0 hb (by linarith) hsplit
  obtain ⟨D, hreg, hmod⟩ := dissection M hn H 𝔽 h𝔽 hdis
  refine ⟨_, D, hreg.trans hU, ?_⟩
  rw [hmod]
  have hcb := one_sub_cos_model H htop
  have hpb : p / b < δ := by
    have hq : b / 2 ≤ b - p := by have := H.hp2; linarith
    have hpq : p * (b - p) = d ^ 2 * (1 + c ^ 2) := by linear_combination (-1 : ℝ) * H.hq
    have p1 : p * (b / 2) ≤ d ^ 2 * (1 + c ^ 2) := by
      rw [← hpq]; exact mul_le_mul_of_nonneg_left hq H.hp.le
    have p2 : d ^ 2 * (1 + c ^ 2) ≤ d * (1 + c ^ 2) := mul_le_mul_of_nonneg_right hdd hK.le
    rw [lt_div_iff₀ (by positivity)] at h4
    rw [div_lt_iff₀ hb]
    have p3 : b * p < b * (δ * b) := by nlinarith
    exact lt_of_mul_lt_mul_left p3 hb.le
  have hang : Real.cos e < Real.cos ((model H).angleAt 1) := by linarith
  have hθ0 : 0 ≤ (model H).angleAt 1 := EuclideanGeometry.angle_nonneg _ _ _
  have : (model H).angleAt 1 < e := by
    by_contra hcon
    have hle : (model H).angleAt 1 ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
    have := Real.cos_le_cos_of_nonneg_of_le_pi he0.le hle (not_lt.mp hcon)
    linarith
  exact lt_of_lt_of_le this (min_le_left _ _)

/-- a dissection gives an element of `AllTriples` -/
theorem mem_allTriples {N : ℕ} (D : SimRD N) {A : Set Plane} (h : D.region = A) :
    (fun l => D.model.angleAt l / Real.pi) ∈ AllTriples A := by
  obtain ⟨idx, hidx⟩ := D.exists_idx
  exact ⟨N, D, idx, h, hidx, fun _ => rfl⟩

/-- **DCG 19, Proposition 1** (infinitely many pairwise non-similar triangles tile `A`) -/
theorem prop1_infinite {A : Set Plane} (hA : SimTrapDec A) : (sA A).Infinite := by
  intro hfin
  set E : Set ℝ := {x | 0 < x ∧ ∃ m ∈ sA A, x ∈ m} with hE
  have hEfin : E.Finite := by
    have : (⋃ m ∈ sA A, {x : ℝ | x ∈ m}).Finite := by
      refine hfin.biUnion (fun m _ => ?_)
      have e : {x : ℝ | x ∈ m} = ↑m.toFinset := by ext x; simp
      rw [e]; exact m.toFinset.finite_toSet
    refine this.subset ?_
    rintro x ⟨_, m, hm, hx⟩
    exact Set.mem_biUnion hm hx
  have hmem : ∀ ε : ℝ, 0 < ε → ∃ x ∈ E, x < ε := by
    intro ε hε
    obtain ⟨N, D, hreg, hlt⟩ := small_angle hA (mul_pos hε Real.pi_pos)
    have hpos : 0 < D.model.angleAt 1 / Real.pi :=
      div_pos (Erdos634.Geometry.Tri.angleAt_pos'' D.model 1) Real.pi_pos
    refine ⟨D.model.angleAt 1 / Real.pi, ⟨hpos, simClass (fun l => D.model.angleAt l / Real.pi),
      ⟨_, mem_allTriples D hreg, rfl⟩, ?_⟩, ?_⟩
    · exact Multiset.mem_map.mpr ⟨1, Finset.mem_univ_val _, rfl⟩
    · rw [div_lt_iff₀ Real.pi_pos]; exact hlt
  obtain ⟨x0, hx0, -⟩ := hmem 1 one_pos
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image E id hEfin ⟨x0, hx0⟩
  obtain ⟨y, hy, hylt⟩ := hmem m hm.1
  exact absurd (hmin y hy) (not_le.mpr hylt)

/-! ### Corollary 15 of the 1990 paper: `s(A) ≤ ℵ₀` -/

theorem lcot_injOn : Set.InjOn lcot (Set.Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  have sx := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have sy := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  unfold lcot at hxy
  rw [div_eq_div_iff sx.ne' sy.ne'] at hxy
  have h : Real.sin (y - x) = 0 := by rw [Real.sin_sub]; linear_combination hxy
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2])).mp h
  linarith

theorem angleAt_lt_pi' (T : Tri) (j : Fin 3) : T.angleAt j < Real.pi := by
  have hsum : T.angleAt 0 + T.angleAt 1 + T.angleAt 2 = Real.pi := cornerAngle_sum T
  have p0 := Erdos634.Geometry.Tri.angleAt_pos'' T 0
  have p1 := Erdos634.Geometry.Tri.angleAt_pos'' T 1
  have p2 := Erdos634.Geometry.Tri.angleAt_pos'' T 2
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- if all cotangents of all tiling triangles of `R` are algebraic over a countable field, `s(R)` is countable -/
theorem countable_sA_of_algebraic {R : Set Plane} (K : IntermediateField ℚ ℝ) [Countable K]
    (h : ∀ (N : ℕ) (D : SimRD N), D.region = R → ∀ l : Fin 3, IsAlgebraic K (lcot (D.model.angleAt l))) :
    (sA R).Countable := by
  have hQ : {x : ℝ | IsAlgebraic K x}.Countable := Algebraic.countable K ℝ
  set S : Set ℝ := {x | x ∈ Set.Ioo 0 Real.pi ∧ IsAlgebraic K (lcot x)} with hS
  have hScount : S.Countable := by
    refine Set.MapsTo.countable_of_injOn (f := lcot) (t := {x : ℝ | IsAlgebraic K x}) ?_ ?_ hQ
    · intro x hx; exact hx.2
    · exact lcot_injOn.mono (fun x hx => hx.1)
  have hT : ((fun x => x / Real.pi) '' S).Countable := hScount.image _
  have hV : {v : Fin 3 → ℝ | ∀ l, v l ∈ (fun x => x / Real.pi) '' S}.Countable := by
    have := Set.countable_univ_pi (fun _ : Fin 3 => hT)
    refine this.mono ?_
    intro v hv l _
    exact hv l
  refine (hV.mono ?_).image simClass
  rintro v ⟨N, D, idx, hreg, -, hv⟩ l
  exact ⟨D.model.angleAt l, ⟨⟨Erdos634.Geometry.Tri.angleAt_pos'' D.model l, angleAt_lt_pi' _ _⟩,
    h N D hreg l⟩, (hv l).symm⟩

theorem countable_adjoin_finite {s : Set ℝ} (hs : s.Finite) : Countable (IntermediateField.adjoin ℚ s) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le ℚ s).trans ?_
  refine max_le (max_le ?_ ?_) le_rfl
  · exact Cardinal.mk_le_aleph0
  · exact Cardinal.mk_le_aleph0_iff.mpr hs.countable.to_subtype

/-- **Corollary 15 (1990)** for a simple polygon (listed vertices distinct, straight vertices allowed) -/
theorem cor15_loop {k : ℕ} [NeZero k] (P : SimpleLoop k) (hinj : Function.Injective P.v) : (sA (loopRegion P)).Countable := by
  haveI : Countable (Erdos634.Draft.Wk57A.Fall P) := countable_adjoin_finite (Set.finite_range _)
  exact countable_sA_of_algebraic (Erdos634.Draft.Wk57A.Fall P)
    (fun N D h l => Erdos634.Draft.Wk57A.thm14_straight P hinj D h l)

/-- **Corollary 15 (1990)** for a convex polygon -/
theorem cor15_convex {M : ℕ} [NeZero M] (P : ConvPoly M) : (sA P.carrier).Countable := by
  have hc : Countable (Erdos634.Draft.Wk45F.F0c P) := by
    unfold Erdos634.Draft.Wk45F.F0c
    exact countable_adjoin_finite (Set.finite_range _)
  exact countable_sA_of_algebraic (Erdos634.Draft.Wk45F.F0c P)
    (fun N D h l => Erdos634.Draft.Wk45G.thm14_convex P D h l)

/-- `s(A) = ℵ₀` from countability and infinitude -/
theorem mk_eq_aleph0 {S : Set (Multiset ℝ)} (hc : S.Countable) (hi : S.Infinite) : #S = ℵ₀ := by
  haveI := hc.to_subtype
  haveI := hi.to_subtype
  exact Cardinal.mk_eq_aleph0 S

/-- **DCG 19, Proposition 1, as printed**: if the polygon `A` can be decomposed into finitely many similar symmetric
trapezoids then `s(A) = ℵ₀` (the print's `s(A) = ∞`). -/
theorem prop1_printed {k : ℕ} [NeZero k] (P : SimpleLoop k) (hinj : Function.Injective P.v)
    (hA : SimTrapDec (loopRegion P)) : #(sA (loopRegion P)) = ℵ₀ :=
  mk_eq_aleph0 (cor15_loop P hinj) (prop1_infinite hA)

/-- the form used in the print's proof: a single symmetric trapezoid `T` has `s(T) = ∞` -/
theorem prop1_single {c b h : ℝ} {T : Set Plane} (hh : 0 < h) (hb : 0 < b) (ha : 0 < b - 2 * h * c)
    (hT : SimTrap c b h T) : (sA T).Infinite := by
  refine prop1_infinite ⟨c, b, h, {T}, hh, hb, ha, ?_, ?_, ?_⟩
  · intro U hU
    rw [Finset.mem_singleton] at hU; rw [hU]; exact hT
  · simp
  · intro U hU U' hU' hne
    rw [Finset.mem_singleton] at hU hU'
    exact absurd (hU.trans hU'.symm) hne

end Erdos634.Draft.Wk79
