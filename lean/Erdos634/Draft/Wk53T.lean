import Erdos634.Draft.Wk53S
import Erdos634.Draft.LaczDCG19T4N10

/-!
# Wk53T: DCG 19 Corollary 5, CONDITIONAL SHELL (Theorem 3 is a hypothesis; this is NOT the printed Corollary 5)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Corollary 5.
The print: `s(A) <= s_1(A) + s_2(A)`, so Theorems 3 and 4 give the Corollary.  Here the three sets are sets of ORDERED angle triples (`/ pi`) of similar-triangle dissections of a region `R`:
`AllTriples R` (every dissection), `RegTriples R` (the dissection is not `Irregular`, i.e. regular), `TriplesR R` (irregular; the corpus set of `LaczFormal4`, bounded by `thm4_true_vertices`).
* `allTriples_eq`: `AllTriples R = RegTriples R ∪ TriplesR R` (every tiling is regular or irregular: the print's `s <= s_1 + s_2`).
* `cor5_shell`: if `RegTriples R` nonempty gives the conclusion (Theorem 3, taken as a hypothesis) and `AllTriples R` is infinite while `TriplesR R` is finite, the conclusion holds.
* `cor5_shell_bound`: if `c < (AllTriples R).ncard` and `(TriplesR R).ncard <= c`, the conclusion holds (the print's second form with `c = c0 n^6`).
* `cor5_polygon`: for a `SimpleLoop` with injective vertices, `c = (144 * 121^4 + 2101^4) * nTrue^6` from `LaczFormal4E.thm4_true_vertices` (Theorem 4, in the corpus, VERIFIED internal).
Honest limits: ordered triples count each similarity class up to 6 times, so `s(A) = infinity` iff `AllTriples` infinite (as printed) but the numerical form compares `ncard` of ordered triples, which is
`>=` the number of classes: a hypothesis `s(A) > c0 n^6` on classes implies the ordered one.  Theorem 3 is NOT proved here.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

/-- ordered angle triples of all similar-triangle dissections of `R` -/
def AllTriples (R : Set Plane) : Set (Fin 3 → ℝ) :=
  {v | ∃ (N : ℕ) (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)), D.region = R ∧
    (∀ i k, D.model.angleAt (idx i k) = (D.tile i).angleAt k) ∧ (∀ l, v l = D.model.angleAt l / Real.pi)}

/-- ordered angle triples of regular dissections of `R` -/
def RegTriples (R : Set Plane) : Set (Fin 3 → ℝ) :=
  {v | ∃ (N : ℕ) (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)), D.region = R ∧
    (∀ i k, D.model.angleAt (idx i k) = (D.tile i).angleAt k) ∧ (∀ l, v l = D.model.angleAt l / Real.pi) ∧ ¬ Irregular D idx}

theorem allTriples_eq (R : Set Plane) : AllTriples R = RegTriples R ∪ TriplesR R := by
  ext v
  constructor
  · rintro ⟨N, D, idx, h1, h2, h3⟩
    by_cases hI : Irregular D idx
    · exact Or.inr ⟨N, D, idx, h1, h2, h3, hI⟩
    · exact Or.inl ⟨N, D, idx, h1, h2, h3, hI⟩
  · rintro (⟨N, D, idx, h1, h2, h3, _⟩ | ⟨N, D, idx, h1, h2, h3, _⟩)
    · exact ⟨N, D, idx, h1, h2, h3⟩
    · exact ⟨N, D, idx, h1, h2, h3⟩

theorem triplesR_sub_all (R : Set Plane) : TriplesR R ⊆ AllTriples R := by
  rw [allTriples_eq]; exact Set.subset_union_right

theorem cor5_shell (R : Set Plane) {Concl : Prop} (thm3 : (RegTriples R).Nonempty → Concl)
    (hfin : (TriplesR R).Finite) (hinf : (AllTriples R).Infinite) : Concl := by
  by_cases h : (RegTriples R).Nonempty
  · exact thm3 h
  · exfalso
    have hreg : RegTriples R = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have : AllTriples R = TriplesR R := by rw [allTriples_eq, hreg, Set.empty_union]
    rw [this] at hinf
    exact hinf hfin

theorem cor5_shell_bound (R : Set Plane) {Concl : Prop} (thm3 : (RegTriples R).Nonempty → Concl) {c : ℕ}
    (hbound : (TriplesR R).ncard ≤ c) (hbig : c < (AllTriples R).ncard) : Concl := by
  by_cases h : (RegTriples R).Nonempty
  · exact thm3 h
  · exfalso
    have hreg : RegTriples R = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have : AllTriples R = TriplesR R := by rw [allTriples_eq, hreg, Set.empty_union]
    rw [this] at hbig
    omega

/-- Corollary 5 for a polygon, with Theorem 3 as a hypothesis: `s(A) = infinity` (infinitely many ordered triples) -/
theorem cor5_polygon {n : ℕ} [NeZero n] (P : SimpleLoop n) (hinj : Function.Injective P.v) {Concl : Prop}
    (thm3 : (RegTriples (loopRegion P)).Nonempty → Concl) (hinf : (AllTriples (loopRegion P)).Infinite) : Concl :=
  cor5_shell (loopRegion P) thm3 (thm4_true_vertices P hinj).2.1 hinf

/-- the quantitative form, `c = (144 * 121^4 + 2101^4) * nTrue^6` -/
theorem cor5_polygon_bound {n : ℕ} [NeZero n] (P : SimpleLoop n) (hinj : Function.Injective P.v) {Concl : Prop}
    (thm3 : (RegTriples (loopRegion P)).Nonempty → Concl)
    (hbig : (144 * 121 ^ 4 + 2101 ^ 4) * (nTrue P) ^ 6 < (AllTriples (loopRegion P)).ncard) : Concl :=
  cor5_shell_bound (loopRegion P) thm3 (thm4_true_vertices P hinj).2.2 hbig

end Erdos634.Draft.Wk53
