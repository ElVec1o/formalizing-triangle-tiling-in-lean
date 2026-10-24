import Mathlib
import Erdos634.Draft.BeesonCol6Lat

/-!
# Beeson (arXiv 1206.2229 v4) Lemma 26: rank of the relation lattice (linear algebra over ℚ)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Definition 7, Lemma 26), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Completes the clauses of Lemma 26 left open in `BeesonCol6Lat`:
* `rank L = 3 - dim_ℚ span_ℚ {a,b,c}`,
* `rank L = 0 ↔ a,b,c linearly independent over ℚ`,
* for `a,b,c > 0`: `rank L = 2 ↔ a/c, b/c rational`,
* for `a = s c`, `b = (1-s²) c`, `c ≠ 0`: `rank L` is 0,1,2 according as `s` has degree ≥3 (or is transcendental), 2, 1 over ℚ.
-/

namespace Erdos634.BeesonCol6

open Module Cardinal

/-- A `ℤ`-submodule of a `ℚ`-vector space has the same rank as its `ℚ`-span. -/
theorem rank_int_eq_rank_rat_span (N : Submodule ℤ ℝ) :
    Module.rank ℤ N = Module.rank ℚ (Submodule.span ℚ (N : Set ℝ)) := by
  apply le_antisymm
  · obtain ⟨s, hs, hli⟩ := exists_set_linearIndependent_of_isDomain ℤ N
    let v : s → ℝ := fun x => (x.1 : ℝ)
    have h1 : LinearIndependent ℤ v := by
      have := (hli : LinearIndependent ℤ (fun x : s => (id x.1 : N))).map' N.subtype
        (Submodule.ker_subtype N)
      exact this
    have h2 : LinearIndependent ℚ v := (LinearIndependent.iff_fractionRing ℤ ℚ).mp h1
    have h3 := rank_span h2
    have h4 : Module.rank ℚ (Submodule.span ℚ (Set.range v)) ≤
        Module.rank ℚ (Submodule.span ℚ (N : Set ℝ)) := by
      apply Submodule.rank_mono
      apply Submodule.span_mono
      rintro _ ⟨x, rfl⟩
      exact x.1.2
    have hinj : Function.Injective v := by
      intro x y hxy
      have : (x.1 : N) = y.1 := Subtype.ext hxy
      exact Subtype.ext this
    have h5 : #(Set.range v) = #s := by
      simpa using Cardinal.mk_range_eq_of_injective hinj
    rw [← hs, ← h5, ← h3]
    exact h4
  · obtain ⟨b, hbN, hspan, hb⟩ := exists_linearIndependent ℚ (N : Set ℝ)
    have hr := rank_span hb
    rw [Subtype.range_coe] at hr
    rw [← hspan, hr]
    let u : b → N := fun x => ⟨x.1, hbN x.2⟩
    have h1 : LinearIndependent ℤ (fun x : b => (x.1 : ℝ)) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hb
    have h2 : LinearIndependent ℤ u := LinearIndependent.of_comp N.subtype h1
    simpa using h2.cardinal_le_rank

/-- the integer-linear map `v ↦ P a + Q b + R c`. -/
def relMap (a b c : ℝ) : (Fin 3 → ℤ) →ₗ[ℤ] ℝ where
  toFun v := (v 0 : ℝ) * a + (v 1 : ℝ) * b + (v 2 : ℝ) * c
  map_add' x y := by simp only [Pi.add_apply]; push_cast; ring
  map_smul' k x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; push_cast; simp only [zsmul_eq_mul]; ring

theorem ker_relMap (a b c : ℝ) : LinearMap.ker (relMap a b c) = AddSubgroup.toIntSubmodule (relLat a b c) := by
  ext v; rfl

theorem range_relMap (a b c : ℝ) :
    LinearMap.range (relMap a b c) = Submodule.span ℤ {a, b, c} := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    show (v 0 : ℝ) * a + (v 1 : ℝ) * b + (v 2 : ℝ) * c ∈ _
    have ha : a ∈ Submodule.span ℤ ({a, b, c} : Set ℝ) := Submodule.subset_span (by simp)
    have hb : b ∈ Submodule.span ℤ ({a, b, c} : Set ℝ) := Submodule.subset_span (by simp)
    have hc : c ∈ Submodule.span ℤ ({a, b, c} : Set ℝ) := Submodule.subset_span (by simp)
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · simpa [zsmul_eq_mul] using Submodule.smul_mem _ (v 0) ha
    · simpa [zsmul_eq_mul] using Submodule.smul_mem _ (v 1) hb
    · simpa [zsmul_eq_mul] using Submodule.smul_mem _ (v 2) hc
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by simp [relMap]⟩
    · exact ⟨![0, 1, 0], by simp [relMap]⟩
    · exact ⟨![0, 0, 1], by simp [relMap]⟩

/-- **Lemma 26, rank formula** (Beeson 1206.2229 v4): `rank L = 3 - dim_ℚ span_ℚ {a,b,c}`. -/
theorem relLat_finrank (a b c : ℝ) :
    Module.finrank ℤ (relLat a b c) =
      3 - Module.finrank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) := by
  set K := LinearMap.ker (relMap a b c) with hK
  have hnull := rank_quotient_add_rank_of_isDomain K
  have hq : Module.rank ℤ ((Fin 3 → ℤ) ⧸ K) = Module.rank ℤ (Submodule.span ℤ ({a, b, c} : Set ℝ)) := by
    rw [← range_relMap]
    exact (LinearMap.quotKerEquivRange (relMap a b c)).rank_eq
  have hspan : Module.rank ℤ (Submodule.span ℤ ({a, b, c} : Set ℝ)) =
      Module.rank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) := by
    rw [rank_int_eq_rank_rat_span, Submodule.span_span_of_tower]
  have h3 : Module.rank ℤ (Fin 3 → ℤ) = 3 := by simp
  have hKe : Module.rank ℤ (relLat a b c) = Module.rank ℤ K := rfl
  have hfinK : Module.rank ℤ K < ℵ₀ := by
    have : Module.rank ℤ K ≤ Module.rank ℤ (Fin 3 → ℤ) := Submodule.rank_le K
    rw [h3] at this
    exact lt_of_le_of_lt this (Cardinal.natCast_lt_aleph0 (n := 3))
  have hfinQ : Module.rank ℤ ((Fin 3 → ℤ) ⧸ K) < ℵ₀ := by
    have : Module.rank ℤ ((Fin 3 → ℤ) ⧸ K) ≤ 3 := by
      rw [← h3, ← hnull]; exact le_self_add
    exact lt_of_le_of_lt this (Cardinal.natCast_lt_aleph0 (n := 3))
  have e1 : Module.finrank ℤ ((Fin 3 → ℤ) ⧸ K) + Module.finrank ℤ K = 3 := by
    have := congrArg Cardinal.toNat hnull
    have := (Cardinal.toNat_add hfinQ hfinK).symm.trans this
    simpa [Module.finrank] using this
  have e2 : Module.finrank ℤ ((Fin 3 → ℤ) ⧸ K) = Module.finrank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) := by
    unfold Module.finrank
    rw [hq, hspan]
  have e3 : Module.finrank ℤ (relLat a b c) = Module.finrank ℤ K := by
    unfold Module.finrank; rw [hKe]
  omega

theorem range_triple (a b c : ℝ) : Set.range ![a, b, c] = ({a, b, c} : Set ℝ) := by
  ext x; simp [Fin.exists_fin_succ, eq_comm]; tauto

instance finDimTriple (a b c : ℝ) : FiniteDimensional ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) :=
  FiniteDimensional.span_of_finite ℚ (Set.toFinite _)

instance finDimPair (a b : ℝ) : FiniteDimensional ℚ (Submodule.span ℚ ({a, b} : Set ℝ)) :=
  FiniteDimensional.span_of_finite ℚ (Set.toFinite _)

/-- `dim_ℚ span {a,b,c} ≤ 3`. -/
theorem finrank_span_triple_le (a b c : ℝ) :
    Module.finrank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) ≤ 3 := by
  have := finrank_range_le_card (R := ℚ) ![a, b, c]
  rw [range_triple] at this
  simpa [Set.finrank] using this

/-- `dim_ℚ span {a,b,c} = 3 ↔ a, b, c` linearly independent over ℚ. -/
theorem finrank_span_triple_eq_three_iff (a b c : ℝ) :
    Module.finrank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) = 3 ↔ LinearIndependent ℚ ![a, b, c] := by
  rw [linearIndependent_iff_card_eq_finrank_span, range_triple]
  simp [Set.finrank, eq_comm]

/-- **Lemma 26, rank 0**: `rank L = 0 ↔ a, b, c` linearly independent over ℚ. -/
theorem relLat_finrank_eq_zero_iff (a b c : ℝ) :
    Module.finrank ℤ (relLat a b c) = 0 ↔ LinearIndependent ℚ ![a, b, c] := by
  rw [← finrank_span_triple_eq_three_iff, relLat_finrank]
  have := finrank_span_triple_le a b c
  omega

/-- **Lemma 26, rank 2**: for `c ≠ 0`, `rank L = 2 ↔ a/c, b/c` rational (equivalently `dim span = 1`). -/
theorem relLat_finrank_eq_two_iff {a b c : ℝ} (hc : c ≠ 0) :
    Module.finrank ℤ (relLat a b c) = 2 ↔ ∃ q r : ℚ, a = q * c ∧ b = r * c := by
  rw [relLat_finrank]
  have hle := finrank_span_triple_le a b c
  have hcmem : c ∈ Submodule.span ℚ ({a, b, c} : Set ℝ) := Submodule.subset_span (by simp)
  have hpos : 1 ≤ Module.finrank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) := by
    have : Module.finrank ℚ (Submodule.span ℚ ({c} : Set ℝ)) = 1 := finrank_span_singleton hc
    rw [← this]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    intro x hx; simp at hx; simp [hx]
  constructor
  · intro h
    have hd : Module.finrank ℚ (Submodule.span ℚ ({a, b, c} : Set ℝ)) = 1 := by omega
    have hsc : Module.finrank ℚ (Submodule.span ℚ ({c} : Set ℝ)) = 1 := finrank_span_singleton hc
    have hle2 : Submodule.span ℚ ({c} : Set ℝ) ≤ Submodule.span ℚ ({a, b, c} : Set ℝ) :=
      Submodule.span_mono (by intro x hx; simp at hx; simp [hx])
    have heq := Submodule.eq_of_le_of_finrank_eq hle2 (by rw [hd, hsc])
    have ha : a ∈ Submodule.span ℚ ({c} : Set ℝ) := by
      rw [heq]; exact Submodule.subset_span (by simp)
    have hb : b ∈ Submodule.span ℚ ({c} : Set ℝ) := by
      rw [heq]; exact Submodule.subset_span (by simp)
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨q, r, by rw [← hq]; simp [Rat.smul_def], by rw [← hr]; simp [Rat.smul_def]⟩
  · rintro ⟨q, r, rfl, rfl⟩
    have : Submodule.span ℚ ({(q : ℝ) * c, (r : ℝ) * c, c} : Set ℝ) ≤ Submodule.span ℚ ({c} : Set ℝ) := by
      rw [Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Submodule.mem_span_singleton.mpr ⟨q, by simp [Rat.smul_def]⟩
      · exact Submodule.mem_span_singleton.mpr ⟨r, by simp [Rat.smul_def]⟩
      · exact Submodule.mem_span_singleton_self _
    have := Submodule.finrank_mono this
    rw [finrank_span_singleton hc] at this
    omega

/-- **Lemma 26 (full, rank 2 with all three ratios)**: for a tile with `a,b,c > 0`,
`rank L = 2 ↔ a/c, b/c, a/b` all rational. -/
theorem relLat_finrank_eq_two_iff_ratios {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Module.finrank ℤ (relLat a b c) = 2 ↔
      ((∃ q : ℚ, a / c = q) ∧ (∃ r : ℚ, b / c = r) ∧ (∃ t : ℚ, a / b = t)) := by
  rw [relLat_finrank_eq_two_iff hc.ne']
  constructor
  · rintro ⟨q, r, rfl, rfl⟩
    have hr : (r : ℝ) ≠ 0 := by
      intro h; rw [h] at hb; simp at hb
    refine ⟨⟨q, by field_simp⟩, ⟨r, by field_simp⟩, ⟨q / r, ?_⟩⟩
    push_cast; field_simp
  · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩, -⟩
    exact ⟨q, r, by field_simp at hq; linarith, by field_simp at hr; linarith⟩

/-! ### The case `3α + 2β = π`: `a = s c`, `b = (1 - s²) c` -/

section Quad
open Polynomial
variable {s c : ℝ}

/-- rank 0 branch: `s` transcendental or of degree `≥ 3` makes `s c, (1-s²) c, c` independent over ℚ. -/
theorem quad_linInd (hc : c ≠ 0) (h : ¬ IsAlgebraic ℚ s ∨ 3 ≤ (minpoly ℚ s).natDegree) :
    LinearIndependent ℚ ![s * c, (1 - s ^ 2) * c, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Rat.smul_def] at hg
  set f : ℚ[X] := C (-g 1) * X ^ 2 + C (g 0) * X + C (g 1 + g 2) with hf
  have hev : Polynomial.aeval s f = 0 := by
    have h1 : (-(g 1 : ℝ) * s ^ 2 + g 0 * s + (g 1 + g 2)) * c = 0 := by rw [← hg]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_right hc
    have e : Polynomial.aeval s f = -(g 1 : ℝ) * s ^ 2 + g 0 * s + (g 1 + g 2) := by
      simp [hf]
    rw [e]; exact h2
  have hf0 : f = 0 := by
    by_contra hne
    have hal : IsAlgebraic ℚ s := ⟨f, hne, hev⟩
    rcases h with h | h
    · exact h hal
    · have hdvd := minpoly.dvd ℚ s hev
      have h3 := Polynomial.natDegree_le_of_dvd hdvd hne
      have h4 : f.natDegree ≤ 2 := Polynomial.natDegree_quadratic_le
      omega
  have c2 := congrArg (fun p => p.coeff 2) hf0
  have c1 := congrArg (fun p => p.coeff 1) hf0
  have c0 := congrArg (fun p => p.coeff 0) hf0
  simp [hf, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at c2 c1 c0
  intro i
  fin_cases i
  · simpa using c1
  · simpa using c2
  · simp; linarith

/-- rank 0 for the `3α+2β=π` family. -/
theorem quad_rank_zero (hc : c ≠ 0) (h : ¬ IsAlgebraic ℚ s ∨ 3 ≤ (minpoly ℚ s).natDegree) :
    Module.finrank ℤ (relLat (s * c) ((1 - s ^ 2) * c) c) = 0 :=
  (relLat_finrank_eq_zero_iff _ _ _).mpr (quad_linInd hc h)

/-- rank 2 for the `3α+2β=π` family: `s` of degree 1 (rational). -/
theorem quad_rank_two (hc : c ≠ 0) (hn : (minpoly ℚ s).natDegree = 1) :
    Module.finrank ℤ (relLat (s * c) ((1 - s ^ 2) * c) c) = 2 := by
  rw [relLat_finrank_eq_two_iff hc]
  obtain ⟨q, hq⟩ := (minpoly.natDegree_eq_one_iff (A := ℚ) (B := ℝ) (x := s)).mp hn
  refine ⟨q, 1 - q ^ 2, ?_, ?_⟩
  · simp [← hq]
  · push_cast; simp [← hq]

/-- rank 1 for the `3α+2β=π` family: `s` of degree exactly 2. -/
theorem quad_rank_one (hc : c ≠ 0) (hal : IsAlgebraic ℚ s) (hn : (minpoly ℚ s).natDegree = 2) :
    Module.finrank ℤ (relLat (s * c) ((1 - s ^ 2) * c) c) = 1 := by
  rw [relLat_finrank]
  have hint : IsIntegral ℚ s := hal.isIntegral
  -- s^2 = -c1 s - c0
  have hmon : (minpoly ℚ s).Monic := minpoly.monic hint
  have hev := minpoly.aeval ℚ s
  rw [Polynomial.aeval_eq_sum_range, hn] at hev
  have hl : (minpoly ℚ s).coeff 2 = 1 := by
    have := hmon.coeff_natDegree; rwa [hn] at this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hl, Rat.smul_def] at hev
  simp at hev
  -- d ≤ 2
  have hirr : ∀ q : ℚ, s ≠ q := by
    intro q hq
    have : s ∈ (algebraMap ℚ ℝ).range := ⟨q, hq.symm⟩
    have h1 := (minpoly.natDegree_eq_one_iff (A := ℚ) (B := ℝ) (x := s)).mpr this
    omega
  have hle : Module.finrank ℚ (Submodule.span ℚ ({s * c, (1 - s ^ 2) * c, c} : Set ℝ)) ≤ 2 := by
    have hsub : Submodule.span ℚ ({s * c, (1 - s ^ 2) * c, c} : Set ℝ) ≤
        Submodule.span ℚ ({s * c, c} : Set ℝ) := by
      rw [Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · refine Submodule.mem_span_pair.mpr ⟨(minpoly ℚ s).coeff 1, 1 + (minpoly ℚ s).coeff 0, ?_⟩
        simp only [Rat.smul_def]
        have : (s ^ 2 : ℝ) = -((minpoly ℚ s).coeff 1 * s) - (minpoly ℚ s).coeff 0 := by linarith
        push_cast
        rw [show (1 - s ^ 2) = 1 + ((minpoly ℚ s).coeff 1 * s + (minpoly ℚ s).coeff 0) by rw [this]; ring]
        ring
      · exact Submodule.subset_span (by simp)
    refine (Submodule.finrank_mono hsub).trans ?_
    have := finrank_range_le_card (R := ℚ) ![s * c, c]
    have hr : Set.range ![s * c, c] = ({s * c, c} : Set ℝ) := by
      ext x; simp [Fin.exists_fin_succ, eq_comm]; tauto
    rw [hr] at this
    simpa [Set.finrank] using this
  -- d ≥ 2
  have hge : 2 ≤ Module.finrank ℚ (Submodule.span ℚ ({s * c, (1 - s ^ 2) * c, c} : Set ℝ)) := by
    have hli : LinearIndependent ℚ ![c, s * c] := by
      rw [LinearIndependent.pair_iff]
      intro p q hpq
      simp only [Rat.smul_def] at hpq
      have h1 : ((p : ℝ) + q * s) * c = 0 := by rw [← hpq]; ring
      have h2 := (mul_eq_zero.mp h1).resolve_right hc
      by_cases hq : q = 0
      · subst hq; simp at h2; exact ⟨by exact_mod_cast h2, rfl⟩
      · exfalso
        apply hirr (-p / q)
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
        push_cast; field_simp; linarith
    have hr : Set.range ![c, s * c] = ({c, s * c} : Set ℝ) := by
      ext x; simp [Fin.exists_fin_succ, eq_comm]; tauto
    have h2 := (linearIndependent_iff_card_eq_finrank_span.mp hli)
    rw [hr] at h2
    have hsub : Submodule.span ℚ ({c, s * c} : Set ℝ) ≤
        Submodule.span ℚ ({s * c, (1 - s ^ 2) * c, c} : Set ℝ) :=
      Submodule.span_mono (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp)
    have := Submodule.finrank_mono hsub
    simp [Set.finrank] at h2
    omega
  omega

end Quad

/-- witness (rank 2 branch): the rational triple `(2,3,4)` has `rank L = 2`; and the `3α+2β=π` family with `s = 1/2`, `c = 4`
(tile `(2,3,4)`, `3 = (1-1/4)·4`) falls under `quad_rank_two`. -/
theorem wit_rank_two : Module.finrank ℤ (relLat 2 3 4) = 2 ∧
    Module.finrank ℤ (relLat ((1 / 2 : ℝ) * 4) ((1 - (1 / 2 : ℝ) ^ 2) * 4) 4) = 2 := by
  refine ⟨(relLat_finrank_eq_two_iff (by norm_num)).mpr ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩, ?_⟩
  have hn : (minpoly ℚ (1 / 2 : ℝ)).natDegree = 1 :=
    (minpoly.natDegree_eq_one_iff (A := ℚ) (B := ℝ) (x := (1 / 2 : ℝ))).mpr ⟨1 / 2, by simp⟩
  exact quad_rank_two (by norm_num) hn

end Erdos634.BeesonCol6

#print axioms Erdos634.BeesonCol6.relLat_finrank
#print axioms Erdos634.BeesonCol6.quad_rank_zero
#print axioms Erdos634.BeesonCol6.quad_rank_one
#print axioms Erdos634.BeesonCol6.quad_rank_two
#print axioms Erdos634.BeesonCol6.relLat_finrank_eq_zero_iff
#print axioms Erdos634.BeesonCol6.relLat_finrank_eq_two_iff_ratios
#print axioms Erdos634.BeesonCol6.wit_rank_two
