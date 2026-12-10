import Mathlib
import Erdos634.Draft.LaczFormal1990F4b

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3 for non-convex P -- leaf LocB: local convexity at a non-vertex edge point

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

Step 2(b) of `internal working notes`.
`local_halfplane_convex`: if inside a ball `ball p ε` the frontier of `Z` lies on the line `{oriL A B = 0}` and that line piece lies in `Z`,
then `Z ∩ ball p ε` is convex (it is one of: the ball, a closed half ball, the chord).  This is the half-plane classification:
each open half ball is connected and misses the frontier, so lies in `Z` or in its complement.
-/

namespace Erdos634.Laczkovich.L1990Loc

open Erdos634.Geometry Erdos634.CertCoord

/-- orientation (signed area) of `x` with respect to the directed line `a → b`. -/
def oriL (a b x : Plane) : ℝ := (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)

theorem oriL_comb (a b x y : Plane) {s t : ℝ} (hst : s + t = 1) :
    oriL a b (s • x + t • y) = s * oriL a b x + t * oriL a b y := by
  unfold oriL
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have : t = 1 - s := by linarith
  subst this
  ring

/-- the preimage of a convex set of reals under the affine orientation function, inside a ball, is convex. -/
theorem convex_ball_oriL (a b p : Plane) (ε : ℝ) {S : Set ℝ} (hS : Convex ℝ S) :
    Convex ℝ (Metric.ball p ε ∩ {q | oriL a b q ∈ S}) := by
  refine (convex_ball p ε).inter ?_
  intro x hx y hy s t hs ht hst
  show oriL a b (s • x + t • y) ∈ S
  rw [oriL_comb a b x y hst]
  exact hS hx hy hs ht hst

/-- an open convex set that misses the frontier of `Z` lies in `Z` or in its complement. -/
theorem sub_or_disj {Z S : Set Plane} (hS : Convex ℝ S) (hfr : ∀ q ∈ S, q ∉ frontier Z) :
    S ⊆ Z ∨ S ⊆ Zᶜ := by
  have hdisj : Disjoint (interior Z) (closure Z)ᶜ := by
    rw [Set.disjoint_compl_right_iff_subset]
    exact interior_subset.trans subset_closure
  have hcov : S ⊆ interior Z ∪ (closure Z)ᶜ := by
    intro q hq
    by_cases hc : q ∈ closure Z
    · left
      by_contra hi
      exact hfr q hq ⟨hc, hi⟩
    · right; exact hc
  rcases hS.isPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hdisj hcov with h | h
  · left; exact h.trans interior_subset
  · right
    intro q hq hqZ
    exact h hq (subset_closure hqZ)

/-- **Half-plane classification.** -/
theorem local_halfplane_convex {Z : Set Plane} (A B p : Plane) (ε : ℝ)
    (hfr : ∀ q ∈ Metric.ball p ε, q ∈ frontier Z → oriL A B q = 0)
    (hline : ∀ q ∈ Metric.ball p ε, oriL A B q = 0 → q ∈ Z) :
    Convex ℝ (Z ∩ Metric.ball p ε) := by
  set Hp : Set Plane := Metric.ball p ε ∩ {q | oriL A B q ∈ Set.Ioi (0 : ℝ)} with hHp
  set Hm : Set Plane := Metric.ball p ε ∩ {q | oriL A B q ∈ Set.Iio (0 : ℝ)} with hHm
  have cHp : Convex ℝ Hp := convex_ball_oriL A B p ε (convex_Ioi 0)
  have cHm : Convex ℝ Hm := convex_ball_oriL A B p ε (convex_Iio 0)
  have fp : ∀ q ∈ Hp, q ∉ frontier Z := fun q hq hf => by
    have := hfr q hq.1 hf
    have h2 : (0 : ℝ) < oriL A B q := hq.2
    linarith
  have fm : ∀ q ∈ Hm, q ∉ frontier Z := fun q hq hf => by
    have := hfr q hq.1 hf
    have h2 : oriL A B q < 0 := hq.2
    linarith
  -- common description: Z ∩ ball = ball ∩ preimage of S
  have key : ∀ S : Set ℝ, Convex ℝ S → (∀ t, t = 0 → t ∈ S) →
      (∀ t, 0 < t → (t ∈ S ↔ Hp ⊆ Z)) → (∀ t, t < 0 → (t ∈ S ↔ Hm ⊆ Z)) →
      Convex ℝ (Z ∩ Metric.ball p ε) := by
    intro S hS h0 hpos hneg
    have e : Z ∩ Metric.ball p ε = Metric.ball p ε ∩ {q | oriL A B q ∈ S} := by
      ext q
      constructor
      · rintro ⟨hqZ, hqb⟩
        refine ⟨hqb, ?_⟩
        rcases lt_trichotomy (oriL A B q) 0 with h | h | h
        · exact (hneg _ h).2 (by
            rcases sub_or_disj cHm fm with hh | hh
            · exact hh
            · exact absurd hqZ (hh ⟨hqb, h⟩))
        · exact h0 _ h
        · exact (hpos _ h).2 (by
            rcases sub_or_disj cHp fp with hh | hh
            · exact hh
            · exact absurd hqZ (hh ⟨hqb, h⟩))
      · rintro ⟨hqb, hqS⟩
        refine ⟨?_, hqb⟩
        rcases lt_trichotomy (oriL A B q) 0 with h | h | h
        · exact ((hneg _ h).1 hqS) ⟨hqb, h⟩
        · exact hline q hqb h
        · exact ((hpos _ h).1 hqS) ⟨hqb, h⟩
    rw [e]
    exact convex_ball_oriL A B p ε hS
  by_cases hp : Hp ⊆ Z <;> by_cases hm : Hm ⊆ Z
  · exact key Set.univ convex_univ (fun _ _ => trivial) (fun t _ => ⟨fun _ => hp, fun _ => trivial⟩)
      (fun t _ => ⟨fun _ => hm, fun _ => trivial⟩)
  · exact key (Set.Ici 0) (convex_Ici 0) (fun t h => by simp [h])
      (fun t ht => ⟨fun _ => hp, fun _ => ht.le⟩) (fun t ht => ⟨fun h => absurd ht (not_lt.2 h), fun h => absurd h hm⟩)
  · exact key (Set.Iic 0) (convex_Iic 0) (fun t h => by simp [h])
      (fun t ht => ⟨fun h => absurd ht (not_lt.2 h), fun h => absurd h hp⟩) (fun t ht => ⟨fun _ => hm, fun _ => ht.le⟩)
  · exact key {0} (convex_singleton 0) (fun t h => by simp [h])
      (fun t ht => ⟨fun h => absurd (Set.mem_singleton_iff.1 h) ht.ne', fun h => absurd h hp⟩)
      (fun t ht => ⟨fun h => absurd (Set.mem_singleton_iff.1 h) ht.ne, fun h => absurd h hm⟩)

end Erdos634.Laczkovich.L1990Loc

#print axioms Erdos634.Laczkovich.L1990Loc.local_halfplane_convex
