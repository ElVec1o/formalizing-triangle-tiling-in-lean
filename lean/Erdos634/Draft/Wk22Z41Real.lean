import Mathlib
import Erdos634.Draft.BeesonZ41
import Erdos634.Draft.BeesonRF23D
import Erdos634.EdgeWordConversion

/-!
# Wk22Z41Real: Beeson-Zhang Lemma 4.1 (perfect pairing of the c-internal tiles) for a REAL `CongruentDissection` (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 4.1), Zhang, Beeson-Rosu, Laczkovich (the segment/balance layer is `BeesonRF23`).
Row: Z-L4.1 (map v46: PARTIAL, "abstract family"; blocker "dissection -> supported-tile family with sum len = |segment|").

`BeesonZ41.lemma41` is the printed proof in an abstract family of supported tiles.  Here the family is the set of interior tile edges of a
`CongruentDissection` (segment = maximal segment `msOf`, side = the direction class `eDir`), and the hypothesis "equal total length on the two sides of
every segment" is exactly `BeesonRF23D.class_balance` (from `opposite_cover_real`).  No convexity of the target is used: only interior edges occur,
which is what "c-internal" means in the print; the print's "because the polygon is convex, PQ is an internal segment" is not needed.
* `lemma41_edges`: if `a/b` is rational and `c/a` irrational (`a,b,c` the model's side lengths `sideLen D 0,1,2`), the interior tile edges of length `c` admit a
  fixed-point-free involution `sigma` preserving the maximal segment and reversing the direction (so the two tiles lie on opposite sides of the line).
The tile form (every tile has exactly one c-edge, so the c-edge pairing is a perfect pairing of the c-internal tiles) and the witness of the hypotheses (the `K = 2`
ladder of the right isosceles triangle, sides `1, 1, sqrt 2`) are in the next leaf `Wk22Z41Tiles` (`lemma41_tiles`, `lemma41_witness`).
NOT done (named): the printed hypothesis "tiling of a convex polygon" (here: any `CongruentDissection` of a triangle; polygon targets other than triangles
are not a `CongruentDissection`, `CongruentRegionDissection` has no `eDir`/`intEdges`/`class_balance` development); that the witness has a c-internal pair is not checked.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.BeesonRF23

namespace Erdos634.Draft.Wk22Z41Real

variable {N : ℕ}

theorem sideLen_pos (D : CongruentDissection N) (i : Fin 3) : 0 < sideLen D i := by
  unfold sideLen
  apply dist_pos.mpr
  intro h
  have := D.model.indep.injective h
  revert this
  fin_cases i <;> decide

theorem eLen_cases (D : CongruentDissection N) (e : Fin N × Fin 3) :
    D.toDissection.eLen e = sideLen D 0 ∨ D.toDissection.eLen e = sideLen D 1 ∨ D.toDissection.eLen e = sideLen D 2 :=
  edge_length_trichotomy D e.1 e.2

theorem dir_neg_ne (d : Dir) : Dir.neg d ≠ d := by
  intro h
  have h1 : -d.1 = d.1 := congrArg Subtype.val h
  have h2 : d.1 = 0 := by
    have : (2 : ℝ) • d.1 = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; simp
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have h3 := d.2
  rw [h2, norm_zero] at h3
  norm_num at h3

/-- the c-length differs from the a-length and from the b-length (from `a/b` rational, `c/a` irrational). -/
theorem c_ne (D : CongruentDissection N) (hab : ∃ q : ℚ, sideLen D 0 / sideLen D 1 = q)
    (hc : ¬ ∃ q : ℚ, sideLen D 2 / sideLen D 0 = q) :
    sideLen D 2 ≠ sideLen D 0 ∧ sideLen D 2 ≠ sideLen D 1 := by
  have ha := sideLen_pos D 0
  have hb := sideLen_pos D 1
  constructor
  · intro h
    exact hc ⟨1, by rw [h, div_self ha.ne']; norm_num⟩
  · intro h
    obtain ⟨q, hq⟩ := hab
    have hq0 : (q : ℝ) ≠ 0 := by
      intro h0; rw [h0] at hq; exact (div_pos ha hb).ne' hq
    exact hc ⟨1 / q, by
      rw [h]; push_cast; rw [← hq]; field_simp⟩

/-- **Beeson-Zhang Lemma 4.1 for a real congruent dissection, edge form.** -/
theorem lemma41_edges (D : CongruentDissection N) (hab : ∃ q : ℚ, sideLen D 0 / sideLen D 1 = q)
    (hc : ¬ ∃ q : ℚ, sideLen D 2 / sideLen D 0 = q) :
    ∃ σ : {e : Fin N × Fin 3 // e ∈ D.toDissection.intEdges} → {e : Fin N × Fin 3 // e ∈ D.toDissection.intEdges},
      ∀ u, D.toDissection.eLen u.1 = sideLen D 2 →
        D.toDissection.eLen (σ u).1 = sideLen D 2 ∧ σ (σ u) = u ∧
        msOf D.toDissection (σ u).1 = msOf D.toDissection u.1 ∧
        D.toDissection.eDir (σ u).1 = Dir.neg (D.toDissection.eDir u.1) := by
  classical
  obtain ⟨hca, hcb⟩ := c_ne D hab hc
  have ha := sideLen_pos D 0
  have hb := sideLen_pos D 1
  choose dS hdS using segDir_exists D.toDissection
  let U := {e : Fin N × Fin 3 // e ∈ D.toDissection.intEdges}
  let kind : U → Fin 3 := fun u =>
    if D.toDissection.eLen u.1 = sideLen D 0 then 0 else if D.toDissection.eLen u.1 = sideLen D 1 then 1 else 2
  have hlen : ∀ u : U, D.toDissection.eLen u.1 = ![sideLen D 0, sideLen D 1, sideLen D 2] (kind u) := by
    intro u
    by_cases h0 : D.toDissection.eLen u.1 = sideLen D 0
    · have hk : kind u = 0 := by
        show (if D.toDissection.eLen u.1 = sideLen D 0 then (0 : Fin 3) else
          if D.toDissection.eLen u.1 = sideLen D 1 then 1 else 2) = 0
        rw [if_pos h0]
      rw [hk]; simpa using h0
    · by_cases h1 : D.toDissection.eLen u.1 = sideLen D 1
      · have hk : kind u = 1 := by
          show (if D.toDissection.eLen u.1 = sideLen D 0 then (0 : Fin 3) else
            if D.toDissection.eLen u.1 = sideLen D 1 then 1 else 2) = 1
          rw [if_neg h0, if_pos h1]
        rw [hk]; simpa using h1
      · have h2 : D.toDissection.eLen u.1 = sideLen D 2 := by
          rcases eLen_cases D u.1 with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        have hk : kind u = 2 := by
          show (if D.toDissection.eLen u.1 = sideLen D 0 then (0 : Fin 3) else
            if D.toDissection.eLen u.1 = sideLen D 1 then 1 else 2) = 2
          rw [if_neg h0, if_neg h1]
        rw [hk]; simpa using h2
  let seg : U → Set Plane := fun u => msOf D.toDissection u.1
  let side : U → Bool := fun u => decide (D.toDissection.eDir u.1 = dS (msOf D.toDissection u.1))
  have hsumT : ∀ s, ∑ u ∈ Finset.univ.filter (fun u : U => seg u = s ∧ side u = true), D.toDissection.eLen u.1
      = ∑ e ∈ ICd D.toDissection s (dS s), D.toDissection.eLen e := by
    intro s
    refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨-, hs, hsd⟩ := Finset.mem_filter.mp hu
      have hs' : msOf D.toDissection u.1 = s := hs
      have hsd' : D.toDissection.eDir u.1 = dS (msOf D.toDissection u.1) := by simpa [side] using hsd
      rw [hs'] at hsd'
      unfold ICd IC
      simp only [Finset.mem_filter]
      exact ⟨⟨u.2, hs'⟩, hsd'⟩
    · intro u _ v _ h
      exact Subtype.ext h
    · intro e he
      unfold ICd IC at he
      simp only [Finset.mem_filter] at he
      obtain ⟨⟨hint, hms⟩, hdir⟩ := he
      refine ⟨⟨e, hint⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hms, ?_⟩
      have : D.toDissection.eDir e = dS (msOf D.toDissection e) := by rw [hms]; exact hdir
      simpa [side] using this
    · intro u _; rfl
  have hsumF : ∀ s, ∑ u ∈ Finset.univ.filter (fun u : U => seg u = s ∧ side u = false), D.toDissection.eLen u.1
      = ∑ e ∈ ICd D.toDissection s (Dir.neg (dS s)), D.toDissection.eLen e := by
    intro s
    refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨-, hs, hsd⟩ := Finset.mem_filter.mp hu
      have hs' : msOf D.toDissection u.1 = s := hs
      have hsd' : ¬ D.toDissection.eDir u.1 = dS (msOf D.toDissection u.1) := by simpa [side] using hsd
      rw [hs'] at hsd'
      have hcases := hdS s u.1 hs'
      have hneg : D.toDissection.eDir u.1 = Dir.neg (dS s) := hcases.resolve_left hsd'
      unfold ICd IC
      simp only [Finset.mem_filter]
      exact ⟨⟨u.2, hs'⟩, hneg⟩
    · intro u _ v _ h
      exact Subtype.ext h
    · intro e he
      unfold ICd IC at he
      simp only [Finset.mem_filter] at he
      obtain ⟨⟨hint, hms⟩, hdir⟩ := he
      refine ⟨⟨e, hint⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hms, ?_⟩
      have h1 : ¬ D.toDissection.eDir e = dS (msOf D.toDissection e) := by
        rw [hms, hdir]; exact dir_neg_ne (dS s)
      simpa [side] using h1
    · intro u _; rfl
  have hsum : ∀ s, ∑ u ∈ Finset.univ.filter (fun u : U => seg u = s ∧ side u = true), D.toDissection.eLen u.1
      = ∑ u ∈ Finset.univ.filter (fun u : U => seg u = s ∧ side u = false), D.toDissection.eLen u.1 := by
    intro s
    rw [hsumT, hsumF]
    exact class_balance D.toDissection s (dS s)
  obtain ⟨σ, hσ⟩ := Erdos634.Draft.BeesonZ41.lemma41 seg side kind (fun u : U => D.toDissection.eLen u.1) ha hb hab hc hlen hsum
  refine ⟨σ, fun u hu => ?_⟩
  have hk : kind u = 2 := by
    simp [kind, hu, hca, hcb]
  obtain ⟨hk2, hinv, hseg, hside⟩ := hσ u hk
  refine ⟨?_, hinv, hseg, ?_⟩
  · have := hlen (σ u)
    rw [hk2] at this
    simpa using this
  · -- opposite direction classes
    have hs : msOf D.toDissection (σ u).1 = msOf D.toDissection u.1 := hseg
    have hc1 := hdS (msOf D.toDissection u.1) u.1 rfl
    have hc2 := hdS (msOf D.toDissection u.1) (σ u).1 hs
    have hneq := dir_neg_ne (dS (msOf D.toDissection u.1))
    rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
    · exfalso; apply hside
      simp [side, hs, h1, h2]
    · rw [h1, h2]
    · rw [h1, h2, Dir.neg_involutive]
    · exfalso; apply hside
      have e1 : ¬ D.toDissection.eDir u.1 = dS (msOf D.toDissection u.1) := by rw [h1]; exact hneq
      have e2 : ¬ D.toDissection.eDir (σ u).1 = dS (msOf D.toDissection (σ u).1) := by rw [hs, h2]; exact hneq
      simp [side, e1, e2]

end Erdos634.Draft.Wk22Z41Real

#print axioms Erdos634.Draft.Wk22Z41Real.sideLen_pos
#print axioms Erdos634.Draft.Wk22Z41Real.c_ne
#print axioms Erdos634.Draft.Wk22Z41Real.lemma41_edges
