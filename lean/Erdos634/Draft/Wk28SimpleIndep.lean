import Mathlib
import Erdos634.Draft.Wk22CSix
import Erdos634.Draft.LaczFormalL9Wit

/-!
# Wk28SimpleIndep: DM 140 (1995), Introduction: "if the angles of a triangle are linearly independent over the rationals then it is simple" (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Laczkovich (Discrete Math. 140 (1995), Introduction; the print cites Laczkovich, Combinatorica 10 (1990), p. 17), Beeson-Zhang (`SimRD`, vertex counts).

Printed: "A triangle will be called simple if, whenever we decompose it into finitely many similar triangles, the pieces are always similar to the original.  For example, if the
angles of a triangle are linearly independent over the rationals then it is simple."  `s(T)` = number of non-similar `A` such that `T` is dissected into finitely many triangles
similar to `A`; "`T` is simple if `s(T) = 1`".

* `simple_of_linIndep` : `T : Tri` with `LinearIndependent Q T.angleAt` (the three angles, as reals over `Q`) gives, for EVERY `N` and every `SimRD N` (finite dissection of `T`
  into triangles similar to the model, any scales, any placement) with region `T.carrier`, `shape D.model = shape T`; hence `sSet T = {shape T}` and `sT T = 1`.
  Reading of the print: "the angles are linearly independent over the rationals" is read literally (the three angles `alpha, beta, gamma`, with `alpha + beta + gamma = pi`).
* Proof: the corner counts `c` of `stile_identity_vtx` (`T`'s angle at its i-th corner = `sum_l c i l * model angle l`) form a rational matrix that is invertible by independence of the
  angles of `T`; then the model angles are independent, `sum_i angle_i = pi = sum_l model_l` forces every column sum to be 1, and each row is nonzero, so `c` is a permutation matrix.
* `linIndep_witness` : a triangle with `LinearIndependent Q T.angleAt` exists (hypothesis exhibited).  Independent reals `u, w, pi` come from `Module.rank Q R = continuum`
  (`exists_linearIndependent_cons_of_lt_rank`), rescaled by nonzero rationals to be positive with sum `< pi`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Laczkovich9 Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal.RG (SimRD)

namespace Erdos634.Draft.Wk28SimpleIndep

open Erdos634.Draft.LaczFormal.T51i14 (sSet sT)

/-- rows/columns combinatorics: nonnegative integer 3x3 matrix with all column sums 1 and all rows nonzero is a permutation matrix. -/
theorem perm_of_cols (c : Fin 3 → Fin 3 → ℕ) (hcol : ∀ l, c 0 l + c 1 l + c 2 l = 1)
    (hrow : ∀ i, 1 ≤ c i 0 + c i 1 + c i 2) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i l, c i l = if τ i = l then 1 else 0 := by
  have h0 := hcol 0
  have h1 := hcol 1
  have h2 := hcol 2
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  have hs : ∀ i, c i 0 + c i 1 + c i 2 = 1 := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have hr : ∀ i, ∃ l, c i l = 1 ∧ ∀ l', l' ≠ l → c i l' = 0 := by
    intro i
    have := hs i
    by_cases a0 : c i 0 = 1
    · exact ⟨0, a0, fun l' hl' => by fin_cases l' <;> simp at hl' ⊢ <;> omega⟩
    by_cases a1 : c i 1 = 1
    · exact ⟨1, a1, fun l' hl' => by fin_cases l' <;> simp at hl' ⊢ <;> omega⟩
    · exact ⟨2, by omega, fun l' hl' => by fin_cases l' <;> simp at hl' ⊢ <;> omega⟩
  choose τ hτ1 hτ0 using hr
  have hinj : Function.Injective τ := by
    intro i j hij
    by_contra hne
    have e1 := hτ1 i
    have e2 := hτ1 j
    rw [← hij] at e2
    generalize τ i = l at e1 e2
    have hsum : ∑ k : Fin 3, c k l = 1 := by simpa [Fin.sum_univ_three] using hcol l
    have hle := Finset.sum_le_sum_of_subset (f := fun k => c k l) (Finset.subset_univ {i, j})
    rw [Finset.sum_pair hne] at hle
    simp only at hle
    omega
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj), fun i l => ?_⟩
  by_cases h : τ i = l
  · subst h; simp [hτ1 i]
  · have : (Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)) i = τ i := rfl
    rw [this]
    simp [h, hτ0 i l (Ne.symm h)]

/-- the linear-algebra core. -/
theorem core (A a : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → ℕ)
    (hA : ∀ i, A i = ∑ l, (c i l : ℝ) * a l) (hind : LinearIndependent ℚ A)
    (hAs : ∑ i, A i = Real.pi) (has : ∑ l, a l = Real.pi) (hpos : ∀ i, 0 < A i) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i, A i = a (τ i) := by
  set M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i l => (c i l : ℚ) with hM
  let ψ : (Fin 3 → ℚ) → ℝ := fun y => ∑ l, (y l : ℝ) * a l
  -- φ g = ψ (Mᵀ g)
  have hφ : ∀ g : Fin 3 → ℚ, ∑ i, g i • A i = ψ (M.transpose.mulVec g) := by
    intro g
    simp only [ψ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hM, Matrix.of_apply, Rat.smul_def]
    simp_rw [hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hlin := (Fintype.linearIndependent_iff.mp hind)
  -- Mᵀ has trivial kernel
  have hker : ∀ g : Fin 3 → ℚ, M.transpose.mulVec g = 0 → g = 0 := by
    intro g hg
    have h0 : ∑ i, g i • A i = 0 := by
      rw [hφ, hg]; simp [ψ]
    funext i
    exact hlin g h0 i
  have hdet : M.transpose.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hv (hker v hMv)
  have hsurj : ∀ y : Fin 3 → ℚ, ∃ g, M.transpose.mulVec g = y := by
    intro y
    refine ⟨M.transpose⁻¹.mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hψ : ∀ y : Fin 3 → ℚ, ψ y = 0 → y = 0 := by
    intro y hy
    obtain ⟨g, rfl⟩ := hsurj y
    have h0 : ∑ i, g i • A i = 0 := by rw [hφ]; exact hy
    have := hlin g h0
    have hg : g = 0 := funext this
    rw [hg]; simp
  -- column sums are 1
  have hy0 : ψ (fun l => (∑ i, (c i l : ℚ)) - 1) = 0 := by
    simp only [ψ]
    have e1 : ∑ l, (((∑ i, (c i l : ℚ)) - 1 : ℚ) : ℝ) * a l = ∑ i, A i - ∑ l, a l := by
      simp_rw [hA]
      push_cast
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, one_mul]
      rw [Finset.sum_comm]
    rw [e1, hAs, has]; ring
  have hcol0 := congrFun (hψ _ hy0)
  have hcol : ∀ l, c 0 l + c 1 l + c 2 l = 1 := by
    intro l
    have h := hcol0 l
    simp only [Pi.zero_apply, sub_eq_zero, Fin.sum_univ_three] at h
    exact_mod_cast h
  have hrow : ∀ i, 1 ≤ c i 0 + c i 1 + c i 2 := by
    intro i
    by_contra hlt
    have z0 : c i 0 = 0 := by omega
    have z1 : c i 1 = 0 := by omega
    have z2 : c i 2 = 0 := by omega
    have := hpos i
    rw [hA, Fin.sum_univ_three, z0, z1, z2] at this
    simp at this
  obtain ⟨τ, hτ⟩ := perm_of_cols c hcol hrow
  refine ⟨τ, fun i => ?_⟩
  rw [hA]
  simp only [hτ]
  simp

/-- every finite dissection of `T` into triangles similar to a model has a model of the shape of `T`. -/
theorem shape_eq_of_linIndep (T : Tri) (hind : LinearIndependent ℚ T.angleAt) {N : ℕ} (D : SimRD N)
    (hreg : D.region = T.carrier) : shape D.model = shape T := by
  obtain ⟨c, ρ, idx, -, -, hc, -⟩ := Erdos634.Draft.LaczFormal.T51i1.stile_identity_vtx D T hreg
  have hind' : LinearIndependent ℚ (fun i => T.angleAt (ρ i)) := hind.comp ρ ρ.injective
  have hs : ∑ i, T.angleAt (ρ i) = Real.pi := by
    rw [Equiv.sum_comp ρ T.angleAt, Fin.sum_univ_three]; exact angle_sum3 T
  have hms : ∑ l, D.model.angleAt l = Real.pi := by
    rw [Fin.sum_univ_three]; exact angle_sum3 D.model
  obtain ⟨τ, hτ⟩ := core (fun i => T.angleAt (ρ i)) D.model.angleAt c hc hind' hs hms
    (fun i => Erdos634.MarchFlank.cornerAngle_pos T (ρ i))
  rw [shape_perm T ρ, shape_perm D.model τ]
  simp only [← hτ]

/-- **DM 140, Introduction: linearly independent angles imply simple.**  `s(T) = 1`: the only similarity class of a model of a finite similar dissection of `T` is the class of `T`. -/
theorem simple_of_linIndep (T : Tri) (hind : LinearIndependent ℚ T.angleAt) :
    (∀ (N : ℕ) (D : SimRD N), D.region = T.carrier → shape D.model = shape T) ∧ sSet T = {shape T} ∧ sT T = 1 := by
  have h1 : ∀ (N : ℕ) (D : SimRD N), D.region = T.carrier → shape D.model = shape T :=
    fun N D hD => shape_eq_of_linIndep T hind D hD
  have h2 : sSet T = {shape T} := by
    ext m
    constructor
    · rintro ⟨N, D, hD, rfl⟩
      exact h1 N D hD
    · intro hm
      rw [Set.mem_singleton_iff] at hm
      subst hm
      exact Erdos634.Draft.Wk22CSix.cSet_subset_sSet T (self_mem_cSet T)
  refine ⟨h1, h2, ?_⟩
  unfold sT
  rw [h2, Set.ncard_singleton]

/-! ### witness: a triangle whose angles are linearly independent over `Q` -/

theorem exists_pos_scale (u : ℝ) (hu : u ≠ 0) (t : ℝ) (ht : 0 < t) : ∃ q : ℚ, 0 < (q : ℝ) * u ∧ (q : ℝ) * u < t := by
  rcases lt_or_gt_of_ne hu with h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t / u < 0 from div_neg_of_pos_of_neg ht h)
    refine ⟨q, ?_, ?_⟩
    · exact mul_pos_of_neg_of_neg hq2 h
    · exact (div_lt_iff_of_neg h).mp hq1
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (0 : ℝ) < t / u from div_pos ht h)
    exact ⟨q, mul_pos hq1 h, (lt_div_iff₀ h).mp hq2⟩

theorem linIndep_witness : ∃ T : Tri, LinearIndependent ℚ T.angleAt := by
  have hpi := Real.pi_pos
  have h1 : LinearIndependent ℚ (![Real.pi] : Fin 1 → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 • Real.pi = 0 := by simpa using hg
    have : g 0 = 0 := by
      rcases smul_eq_zero.mp hg0 with h | h
      · exact h
      · exact absurd h hpi.ne'
    intro i; fin_cases i; exact this
  have hr1 : ((1 : ℕ) : Cardinal) < Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]; exact Cardinal.nat_lt_continuum 1
  have hr2 : ((2 : ℕ) : Cardinal) < Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]; exact Cardinal.nat_lt_continuum 2
  obtain ⟨x, hx⟩ := exists_linearIndependent_cons_of_lt_rank h1 hr1
  obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_rank hx hr2
  have hxne : x ≠ 0 := by
    intro h0
    have := hx.ne_zero 0
    simp [h0] at this
  have hyne : y ≠ 0 := by
    intro h0
    have := hy.ne_zero 0
    simp [h0] at this
  have hv : ∀ g : Fin 3 → ℚ, g 0 • y + g 1 • x + g 2 • Real.pi = 0 → ∀ i, g i = 0 := by
    intro g hg
    apply Fintype.linearIndependent_iff.mp hy g
    rw [Fin.sum_univ_three]
    first | exact hg | simpa using hg
  obtain ⟨p, hp0, hp1⟩ := exists_pos_scale y hyne (Real.pi / 3) (by positivity)
  obtain ⟨q, hq0, hq1⟩ := exists_pos_scale x hxne (Real.pi / 3) (by positivity)
  have hp : (p : ℝ) ≠ 0 := by intro h; rw [h] at hp0; simp at hp0
  have hq : (q : ℝ) ≠ 0 := by intro h; rw [h] at hq0; simp at hq0
  have hpq : p ≠ 0 := by exact_mod_cast hp
  have hqq : q ≠ 0 := by exact_mod_cast hq
  obtain ⟨T, hT0, hT1⟩ := Erdos634.Draft.LaczFormal.exists_tri_angles (α := (p : ℝ) * y) (β := (q : ℝ) * x) hp0 hq0
    (by linarith)
  have hT2 : T.angleAt 2 = Real.pi - (p : ℝ) * y - (q : ℝ) * x := by
    have := angle_sum3 T
    rw [hT0, hT1] at this; linarith
  refine ⟨T, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three, hT0, hT1, hT2] at hg
  simp only [Rat.smul_def] at hg
  have key := hv ![g 0 * p - g 2 * p, g 1 * q - g 2 * q, g 2] (by
    simp only [Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    linear_combination hg)
  have e0 : g 0 * p - g 2 * p = 0 := by simpa using key 0
  have e1 : g 1 * q - g 2 * q = 0 := by simpa using key 1
  have e2 : g 2 = 0 := by simpa using key 2
  intro i
  fin_cases i
  · show g 0 = 0
    rw [e2] at e0
    have : g 0 * p = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hpq
  · show g 1 = 0
    rw [e2] at e1
    have : g 1 * q = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hqq
  · exact e2

theorem simple_of_linIndep_witness : ∃ T : Tri, LinearIndependent ℚ T.angleAt ∧ sSet T = {shape T} ∧ sT T = 1 := by
  obtain ⟨T, hT⟩ := linIndep_witness
  exact ⟨T, hT, (simple_of_linIndep T hT).2⟩

end Erdos634.Draft.Wk28SimpleIndep

#print axioms Erdos634.Draft.Wk28SimpleIndep.perm_of_cols
#print axioms Erdos634.Draft.Wk28SimpleIndep.core
#print axioms Erdos634.Draft.Wk28SimpleIndep.simple_of_linIndep
#print axioms Erdos634.Draft.Wk28SimpleIndep.simple_of_linIndep_witness
