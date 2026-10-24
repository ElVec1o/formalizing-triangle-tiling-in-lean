import Erdos634.Draft.BeesonRF23D

/-!
# Essential segments (Beeson 1206.1974 v7 Lemmas 10.4, 10.6; 1206.2229 v4 Def. 3 (iii) and the Remark after it), stand-alone form

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7 Section 10; 1206.2229 v4 Definition 3, Lemma 8), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

For a `CongruentDissection` with tile sides `a = |m1 m2|`, `b = |m0 m2|`, `c = |m0 m1|` and a maximal segment `S` (point set `S`, `IsMaxSet`), `vS S d` is the class-count vector `(#a, #b, #c)` of the interior tile
edges of `S` with unit direction `d` (those whose tile lies on the left of `S` for the orientation `d`).  `S` is *essential* if `vS S d ≠ vS S (-d)` for one (equivalently both) directions,
i.e. the two sides do not carry the same number of edges of each length.
* `nu_orth`: `(vS S d - vS S (-d)) . (a,b,c) = 0` (the integral relation of the printed Remark), for EVERY maximal segment.
* `essential_segment_relation`: an essential maximal segment yields a nontrivial relation, hence an `a`-relation `j a = u b + v c`, a `b`-relation or a `c`-relation with `j > 0`, `u, v >= 0` (Def. 3 (i)).
Printed Lemma 10.4/10.6 clauses about the specific relations `jb = ua + vc` (b-relation), `Ja = Ub + Vc`, `jc = pa + qb` are the three cases of `essential_segment_relation`; the further
content of those lemmas (the choice of the segment from Gamma_a/Gamma_b/Gamma_c, the printed gap at the stars) is NOT here.
-/

open Set
open scoped Classical

namespace Erdos634.Draft.BeesonRF23

open Erdos634.Geometry Erdos634.Draft.BeesonRF19

variable {N : ℕ}

/-- the model side lengths -/
noncomputable abbrev sidea (D : CongruentDissection N) : ℝ := dist (D.model.pts 1) (D.model.pts 2)
noncomputable abbrev sideb (D : CongruentDissection N) : ℝ := dist (D.model.pts 0) (D.model.pts 2)
noncomputable abbrev sidec (D : CongruentDissection N) : ℝ := dist (D.model.pts 0) (D.model.pts 1)

/-- class-count vector of the interior edges of the maximal segment `S` with direction `d` -/
noncomputable abbrev vS (D : CongruentDissection N) (S : Set Plane) (d : Dir) : Fin 3 → ℤ :=
  VS D.toDissection (ev D.toDissection (sidea D) (sideb D) (sidec D)) S d

theorem sides_pos (D : CongruentDissection N) : 0 < sidea D ∧ 0 < sideb D ∧ 0 < sidec D := by
  have hi := D.model.indep.injective
  refine ⟨dist_pos.mpr fun h => ?_, dist_pos.mpr fun h => ?_, dist_pos.mpr fun h => ?_⟩
  · exact absurd (hi h) (by decide)
  · exact absurd (hi h) (by decide)
  · exact absurd (hi h) (by decide)

theorem nu_orth (D : CongruentDissection N) (S : Set Plane) (d : Dir) :
    dotv (sidea D) (sideb D) (sidec D) (vS D S d - vS D S (Dir.neg d)) = 0 := by
  have hd : ∀ d, dotv (sidea D) (sideb D) (sidec D) (vS D S d) = ∑ e ∈ ICd D.toDissection S d, D.eLen e := by
    intro d
    unfold vS VS
    rw [dotv_sum]
    exact Finset.sum_congr rfl fun e _ => dotv_ecv (Erdos634.Draft.BeesonFan9.elen_cases D e)
  rw [dotv_sub, hd, hd, class_balance, sub_self]

theorem cast_toNat (x : ℤ) (hx : 0 ≤ x) : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hx]

theorem rel_core (a b c : ℝ) (x y z : ℤ) (hx : x < 0) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x : ℝ) * a + y * b + z * c = 0) : ∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * a = u * b + v * c := by
  refine ⟨(-x).toNat, y.toNat, z.toNat, by omega, ?_⟩
  rw [cast_toNat _ (by omega), cast_toNat _ hy, cast_toNat _ hz]
  push_cast
  linarith

theorem sign_pattern (x y z : ℤ) (hpos : 0 < x ∨ 0 < y ∨ 0 < z) (hneg : x < 0 ∨ y < 0 ∨ z < 0) :
    (x < 0 ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (0 < x ∧ y ≤ 0 ∧ z ≤ 0) ∨ (y < 0 ∧ 0 ≤ x ∧ 0 ≤ z) ∨ (0 < y ∧ x ≤ 0 ∧ z ≤ 0) ∨
      (z < 0 ∧ 0 ≤ x ∧ 0 ≤ y) ∨ (0 < z ∧ x ≤ 0 ∧ y ≤ 0) := by
  omega

/-- A nonzero integer vector orthogonal to a positive vector yields an `a`-, `b`- or `c`-relation. -/
theorem relation_of_nu {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x y z : ℤ) (hν : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : (x : ℝ) * a + y * b + z * c = 0) :
    (∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * a = u * b + v * c) ∨ (∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * b = u * a + v * c) ∨
      (∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * c = u * a + v * b) := by
  have hxa : ∀ (t : ℤ) (w : ℝ), 0 < w → t ≠ 0 → ((0 < t) → 0 < (t : ℝ) * w) ∧ ((t < 0) → (t : ℝ) * w < 0) := by
    intro t w hw ht
    refine ⟨fun h => mul_pos (by exact_mod_cast h) hw, fun h => mul_neg_of_neg_of_pos (by exact_mod_cast h) hw⟩
  have hpos : 0 < x ∨ 0 < y ∨ 0 < z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have e1 : (x : ℝ) * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h1) ha.le
    have e2 : (y : ℝ) * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hb.le
    have e3 : (z : ℝ) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3) hc.le
    rcases hν with hx | hy | hz
    · have : x < 0 := lt_of_le_of_ne h1 hx
      have := (hxa x a ha hx).2 this
      linarith
    · have : y < 0 := lt_of_le_of_ne h2 hy
      have := (hxa y b hb hy).2 this
      linarith
    · have : z < 0 := lt_of_le_of_ne h3 hz
      have := (hxa z c hc hz).2 this
      linarith
  have hneg : x < 0 ∨ y < 0 ∨ z < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have e1 : 0 ≤ (x : ℝ) * a := mul_nonneg (by exact_mod_cast h1) ha.le
    have e2 : 0 ≤ (y : ℝ) * b := mul_nonneg (by exact_mod_cast h2) hb.le
    have e3 : 0 ≤ (z : ℝ) * c := mul_nonneg (by exact_mod_cast h3) hc.le
    rcases hν with hx | hy | hz
    · have : 0 < x := lt_of_le_of_ne h1 (Ne.symm hx)
      have := (hxa x a ha hx).1 this
      linarith
    · have : 0 < y := lt_of_le_of_ne h2 (Ne.symm hy)
      have := (hxa y b hb hy).1 this
      linarith
    · have : 0 < z := lt_of_le_of_ne h3 (Ne.symm hz)
      have := (hxa z c hc hz).1 this
      linarith
  rcases sign_pattern x y z hpos hneg with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
  · exact Or.inl (rel_core a b c x y z p1 p2 p3 h)
  · refine Or.inl (rel_core a b c (-x) (-y) (-z) (by omega) (by omega) (by omega) ?_)
    push_cast; linarith
  · exact Or.inr (Or.inl (rel_core b a c y x z p1 p2 p3 (by linarith)))
  · refine Or.inr (Or.inl (rel_core b a c (-y) (-x) (-z) (by omega) (by omega) (by omega) ?_))
    push_cast; linarith
  · exact Or.inr (Or.inr (rel_core c a b z x y p1 p2 p3 (by linarith)))
  · refine Or.inr (Or.inr (rel_core c a b (-z) (-x) (-y) (by omega) (by omega) (by omega) ?_))
    push_cast; linarith

/-- **Essential segment, stand-alone.**  A maximal segment whose two sides carry different class counts yields an `a`-, `b`- or `c`-relation. -/
theorem essential_segment_relation (D : CongruentDissection N) (S : Set Plane) (d : Dir) (hess : vS D S d ≠ vS D S (Dir.neg d)) :
    (∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * sidea D = u * sideb D + v * sidec D) ∨
      (∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * sideb D = u * sidea D + v * sidec D) ∨
      (∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * sidec D = u * sidea D + v * sideb D) := by
  obtain ⟨ha, hb, hc⟩ := sides_pos D
  have hort := nu_orth D S d
  unfold dotv at hort
  simp only [Pi.sub_apply, Int.cast_sub] at hort
  refine relation_of_nu ha hb hc (vS D S d 0 - vS D S (Dir.neg d) 0) (vS D S d 1 - vS D S (Dir.neg d) 1)
    (vS D S d 2 - vS D S (Dir.neg d) 2) ?_ (by push_cast; linarith)
  by_contra hcon
  push Not at hcon
  apply hess
  funext i
  fin_cases i
  · have := hcon.1; simp at this ⊢; omega
  · have := hcon.2.1; simp at this ⊢; omega
  · have := hcon.2.2; simp at this ⊢; omega

end Erdos634.Draft.BeesonRF23

#print axioms Erdos634.Draft.BeesonRF23.nu_orth
#print axioms Erdos634.Draft.BeesonRF23.relation_of_nu
#print axioms Erdos634.Draft.BeesonRF23.essential_segment_relation
