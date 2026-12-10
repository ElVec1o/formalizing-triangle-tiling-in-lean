import Mathlib
import Erdos634.Draft.Wk27L12Core

/-!
# Wk27L12Chain: the chain identity of Laczkovich (Combinatorica 10 (1990), Lemma 12), combinatorial half (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Section 2, Lemma 12), Beeson-Zhang.

The printed proof of Lemma 12 says: "Obviously, the sum of the cycles `d Delta_j` equals the cycle `d P`.  Since `phi` is a collineation, we have `sum d Delta_j' = d P'`".  Here the cycle sum is handled
as follows.  `th z a b = arg((b - z)/(a - z))` is the angle subtended at `z` by the oriented segment `ab` (the term of a winding number).  A *chain* is a finite multiset `E` of weighted oriented segments
`(a, b, s)` with endpoints in a finite set `U`.  A *cochain* is a function `g` on pairs of points of `U` that is antisymmetric and additive on collinear triples (`IsCochain`); `th z` is one for every `z` off the
lines through two points of `U` (`th_isCochain`; this is the winding-number additivity along a line), and so is `th z (phi .) (phi .)` when `phi` is a collineation.
`FRel U E` says that the chain has `sum s * th w a b = 0` at every generic `w` (this is the statement `sum_j [w in Delta_j] = [w in P]` of the ORIGINAL tiling, in winding-number form).
`chain_zero` (conditional on `NetZero U`, the analytic jump step, proved in `Wk27L12Net`): a chain with `FRel` annihilates every cochain: `sum s * g a b = 0`.  Proof: subdivide every segment at the points of `U`
in its interior (the sum is unchanged because `g` is additive on collinear triples; the measure `mu` strictly drops), then, for unit segments, cancel the segments with the same endpoint pair (`NetZero`).
-/

namespace Erdos634.Draft.Wk27L12Chain

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk27L12Core
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

/-- the angle subtended at `z` by the oriented segment `a b`. -/
noncomputable def th (z a b : Plane) : ℝ := Complex.arg ((tC b - tC z) / (tC a - tC z))

theorem th_self (z a : Plane) : th z a a = 0 := by
  unfold th
  by_cases h : tC a - tC z = 0
  · rw [h]; simp
  · rw [div_self h]; simp

theorem th_tri (z u v w : Plane) : th z u v + th z v w + th z w u = 2 * Real.pi * twP u v w z := by
  unfold th twP
  have : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

theorem th_zero_of_oriP (u v w z : Plane) (h0 : oriP u v w = 0) (h1 : z ∉ Lset u v) (h2 : z ∉ Lset v w) (h3 : z ∉ Lset w u) :
    th z u v + th z v w + th z w u = 0 := by
  rcases twP_cases u v w z h0.ge h1 h2 h3 with ⟨hp, -⟩ | ⟨-, ht⟩
  · rw [h0] at hp; exact absurd hp (lt_irrefl _)
  · rw [th_tri, ht]; ring

/-- antisymmetric and additive on collinear triples of `U`. -/
def IsCochain (U : Finset Plane) (g : Plane → Plane → ℝ) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, g a b + g b a = 0) ∧ (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, oriP a b c = 0 → g a b + g b c = g a c)

theorem th_isCochain (U : Finset Plane) {z : Plane} (hz : GenP U z) : IsCochain U (th z) := by
  have anti : ∀ a ∈ U, ∀ b ∈ U, th z a b + th z b a = 0 := by
    intro a ha b hb
    have := th_zero_of_oriP a b a z (by unfold oriP; ring) (hz a ha b hb) (hz b hb a ha) (hz a ha a ha)
    rw [th_self] at this
    linarith
  refine ⟨anti, ?_⟩
  intro a ha b hb c hc h0
  have h := th_zero_of_oriP a b c z h0 (hz a ha b hb) (hz b hb c hc) (hz c hc a ha)
  have := anti a ha c hc
  have := anti c hc a ha
  linarith

/-! ## chains -/

abbrev Edge := Plane × Plane × ℝ

noncomputable def Fsum (g : Plane → Plane → ℝ) (E : Multiset Edge) : ℝ := (E.map (fun e => e.2.2 * g e.1 e.2.1)).sum

def InU (U : Finset Plane) (E : Multiset Edge) : Prop := ∀ e ∈ E, e.1 ∈ U ∧ e.2.1 ∈ U

def FRel (U : Finset Plane) (E : Multiset Edge) : Prop := ∀ w, GenP U w → Fsum (th w) E = 0

noncomputable def mu (U : Finset Plane) (a b : Plane) : ℕ := (U.filter (fun x => x ≠ a ∧ x ≠ b ∧ x ∈ openSegment ℝ a b)).card

noncomputable def Mtot (U : Finset Plane) (E : Multiset Edge) : ℕ := (E.map (fun e => mu U e.1 e.2.1)).sum

theorem Fsum_add (g : Plane → Plane → ℝ) (E F : Multiset Edge) : Fsum g (E + F) = Fsum g E + Fsum g F := by
  unfold Fsum; rw [Multiset.map_add, Multiset.sum_add]

theorem Fsum_cons (g : Plane → Plane → ℝ) (e : Edge) (E : Multiset Edge) : Fsum g (e ::ₘ E) = e.2.2 * g e.1 e.2.1 + Fsum g E := by
  unfold Fsum; rw [Multiset.map_cons, Multiset.sum_cons]

theorem Mtot_cons (U : Finset Plane) (e : Edge) (E : Multiset Edge) : Mtot U (e ::ₘ E) = mu U e.1 e.2.1 + Mtot U E := by
  unfold Mtot; rw [Multiset.map_cons, Multiset.sum_cons]

theorem oriP_of_openSegment {a b x : Plane} (hx : x ∈ openSegment ℝ a b) : oriP a x b = 0 := by
  rw [openSegment_eq_image'] at hx
  obtain ⟨t, -, rfl⟩ := hx
  unfold oriP
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring
/-! ## parametrised lines -/

/-- the point at parameter `p` on the line from `a` (`p = 0`) to `b` (`p = 1`). -/
def lp (a b : Plane) (p : ℝ) : Plane := a + p • (b - a)

theorem lp_zero (a b : Plane) : lp a b 0 = a := by simp [lp]
theorem lp_one (a b : Plane) : lp a b 1 = b := by simp [lp]

theorem lp_inj {a b : Plane} (hab : a ≠ b) {p q : ℝ} (h : lp a b p = lp a b q) : p = q := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  unfold lp at h
  have h' : (p - q) • (b - a) = 0 := by
    rw [sub_smul]; simpa [sub_eq_zero] using h
  rcases smul_eq_zero.mp h' with h0 | h0
  · linarith
  · exact absurd h0 hd

theorem openSeg_lp (a b : Plane) (p q : ℝ) :
    openSegment ℝ (lp a b p) (lp a b q) = (fun r : ℝ => lp a b (p + r * (q - p))) '' Set.Ioo 0 1 := by
  rw [openSegment_eq_image']
  apply Set.image_congr
  intro r _
  unfold lp
  module

theorem mem_openSeg_lp {a b : Plane} {p q : ℝ} {y : Plane} (h : y ∈ openSegment ℝ (lp a b p) (lp a b q)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ y = lp a b (p + r * (q - p)) := by
  rw [openSeg_lp] at h
  obtain ⟨r, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨r, h0, h1, rfl⟩

theorem lp_mem_openSeg {a b : Plane} {p q r : ℝ} (h0 : 0 < r) (h1 : r < 1) : lp a b (p + r * (q - p)) ∈ openSegment ℝ (lp a b p) (lp a b q) := by
  rw [openSeg_lp]
  exact ⟨r, ⟨h0, h1⟩, rfl⟩

/-! ## the measure drops under subdivision -/

theorem mu_split (U : Finset Plane) {a b x : Plane} (hx : x ∈ openSegment ℝ a b) (hxa : x ≠ a) (hxb : x ≠ b) (hxU : x ∈ U) :
    mu U a x + mu U x b < mu U a b := by
  have hab : a ≠ b := by
    rintro rfl
    rw [openSegment_same] at hx
    exact hxa (by simpa using hx)
  have ha0 : a = lp a b 0 := (lp_zero a b).symm
  have hb1 : b = lp a b 1 := (lp_one a b).symm
  have hx' : x ∈ openSegment ℝ (lp a b 0) (lp a b 1) := by rw [lp_zero, lp_one]; exact hx
  obtain ⟨τ, hτ0, hτ1, hxτ⟩ := mem_openSeg_lp hx'
  have hxτ' : x = lp a b τ := by rw [hxτ]; congr 1; ring
  set I1 := U.filter (fun y => y ≠ a ∧ y ≠ x ∧ y ∈ openSegment ℝ a x) with hI1
  set I2 := U.filter (fun y => y ≠ x ∧ y ≠ b ∧ y ∈ openSegment ℝ x b) with hI2
  set I := U.filter (fun y => y ≠ a ∧ y ≠ b ∧ y ∈ openSegment ℝ a b) with hI
  have mem1 : ∀ y, y ∈ openSegment ℝ a x → ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ y = lp a b (σ * τ) := by
    intro y hy
    have : y ∈ openSegment ℝ (lp a b 0) (lp a b τ) := by rw [lp_zero, ← hxτ']; exact hy
    obtain ⟨σ, h0, h1, rfl⟩ := mem_openSeg_lp this
    exact ⟨σ, h0, h1, by congr 1; ring⟩
  have mem2 : ∀ y, y ∈ openSegment ℝ x b → ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ y = lp a b (τ + σ * (1 - τ)) := by
    intro y hy
    have : y ∈ openSegment ℝ (lp a b τ) (lp a b 1) := by rw [lp_one, ← hxτ']; exact hy
    exact mem_openSeg_lp this
  have hsub : I1 ∪ I2 ∪ {x} ⊆ I := by
    intro y hy
    simp only [Finset.mem_union, Finset.mem_singleton, hI1, hI2, Finset.mem_filter] at hy
    simp only [hI, Finset.mem_filter]
    rcases hy with (⟨hyU, hya, hyx, hyseg⟩ | ⟨hyU, hyx, hyb, hyseg⟩) | rfl
    · obtain ⟨σ, h0, h1, hy⟩ := mem1 y hyseg
      refine ⟨hyU, hya, ?_, ?_⟩
      · intro h
        have h' : lp a b (σ * τ) = lp a b 1 := by rw [← hy, h, lp_one]
        have := lp_inj hab h'
        nlinarith [mul_pos h0 hτ0, mul_lt_mul_of_pos_right h1 hτ0]
      · have := lp_mem_openSeg (a := a) (b := b) (p := 0) (q := 1) (r := σ * τ) (by positivity) (by nlinarith [mul_lt_mul_of_pos_right h1 hτ0])
        rw [lp_zero, lp_one] at this
        rw [hy]
        simpa using this
    · obtain ⟨σ, h0, h1, hy⟩ := mem2 y hyseg
      refine ⟨hyU, ?_, hyb, ?_⟩
      · intro h
        have h' : lp a b (τ + σ * (1 - τ)) = lp a b 0 := by rw [← hy, h, lp_zero]
        have := lp_inj hab h'
        nlinarith [mul_pos h0 (sub_pos.mpr hτ1)]
      · have := lp_mem_openSeg (a := a) (b := b) (p := 0) (q := 1) (r := τ + σ * (1 - τ)) (by nlinarith [mul_pos h0 (sub_pos.mpr hτ1)])
          (by nlinarith [mul_lt_mul_of_pos_right h1 (sub_pos.mpr hτ1)])
        rw [lp_zero, lp_one] at this
        rw [hy]
        simpa using this
    · exact ⟨hxU, hxa, hxb, hx⟩
  have hd12 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [hI1, hI2, Finset.mem_filter] at h1 h2
    obtain ⟨σ, hσ0, hσ1, hy1⟩ := mem1 y h1.2.2.2
    obtain ⟨σ', hσ0', hσ1', hy2⟩ := mem2 y h2.2.2.2
    have := lp_inj hab (hy1.symm.trans hy2)
    nlinarith [mul_lt_mul_of_pos_right hσ1 hτ0, mul_pos hσ0' (sub_pos.mpr hτ1)]
  have hx12 : Disjoint (I1 ∪ I2) {x} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, hI1, hI2, Finset.mem_filter]
    rintro (⟨-, -, h, -⟩ | ⟨-, h, -⟩) <;> exact h rfl
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hx12, Finset.card_union_of_disjoint hd12, Finset.card_singleton] at hcard
  unfold mu
  have e1 : (U.filter (fun y => y ≠ a ∧ y ≠ x ∧ y ∈ openSegment ℝ a x)).card = I1.card := rfl
  have e2 : (U.filter (fun y => y ≠ x ∧ y ≠ b ∧ y ∈ openSegment ℝ x b)).card = I2.card := rfl
  have e0 : (U.filter (fun y => y ≠ a ∧ y ≠ b ∧ y ∈ openSegment ℝ a b)).card = I.card := rfl
  rw [e1, e2, e0]
  omega

/-! ## the chain theorem -/

theorem Fsum_cochain_split {U : Finset Plane} {g : Plane → Plane → ℝ} (hg : IsCochain U g) {a b x : Plane} {s : ℝ}
    (ha : a ∈ U) (hb : b ∈ U) (hx : x ∈ U) (hseg : x ∈ openSegment ℝ a b) (E : Multiset Edge) :
    Fsum g ((a, x, s) ::ₘ (x, b, s) ::ₘ E) = Fsum g ((a, b, s) ::ₘ E) := by
  rw [Fsum_cons, Fsum_cons, Fsum_cons]
  have h := hg.2 a ha x hx b hb (oriP_of_openSegment hseg)
  simp only
  rw [← h]
  ring

/-- same unordered endpoint pair. -/
def Same (a b : Plane) (e : Edge) : Prop := (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a)

noncomputable def sgn (a : Plane) (e : Edge) : ℝ := if e.1 = a then 1 else -1

/-- The analytic step (proved in `Wk27L12Net`): in a chain of unit segments satisfying `FRel`, the weighted count of the segments with the endpoint pair `{a, b}` (oriented as `a -> b` positive) vanishes. -/
def NetZero (U : Finset Plane) : Prop :=
  ∀ (E : Multiset Edge) (a b : Plane), InU U E → (∀ e ∈ E, mu U e.1 e.2.1 = 0) → FRel U E → a ∈ U → b ∈ U → a ≠ b → mu U a b = 0 →
    ((E.filter (Same a b)).map (fun e => e.2.2 * sgn a e)).sum = 0

theorem Fsum_same {U : Finset Plane} {g : Plane → Plane → ℝ} (hg : IsCochain U g) {a b : Plane} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (E : Multiset Edge) :
    Fsum g (E.filter (Same a b)) = ((E.filter (Same a b)).map (fun e => e.2.2 * sgn a e)).sum * g a b := by
  unfold Fsum
  rw [← Multiset.sum_map_mul_right]
  apply congrArg
  apply Multiset.map_congr rfl
  intro e he
  rw [Multiset.mem_filter] at he
  rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    simp [sgn, h1]
  · have hba : g b a = - g a b := by have := hg.1 a ha b hb; linarith
    have hs : sgn a e = -1 := by simp [sgn, h1, Ne.symm hab]
    rw [h1, h2, hs, hba]
    ring

theorem FRel_erase_zero {U : Finset Plane} {E : Multiset Edge} (hF : FRel U E) {e : Edge} (he : e ∈ E)
    (h0 : ∀ w, GenP U w → e.2.2 * th w e.1 e.2.1 = 0) : FRel U (E.erase e) := by
  intro w hw
  have h := hF w hw
  rw [← Multiset.cons_erase he, Fsum_cons, h0 w hw] at h
  linarith

theorem unit_case (U : Finset Plane) (hN : NetZero U) : ∀ (n : ℕ) (E : Multiset Edge), Multiset.card E = n → InU U E →
    (∀ e ∈ E, mu U e.1 e.2.1 = 0) → FRel U E → ∀ g, IsCochain U g → Fsum g E = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hU hunit hF g hg
    rcases Multiset.empty_or_exists_mem E with hE | ⟨e, he⟩
    · subst hE; simp [Fsum]
    · obtain ⟨a, b, s⟩ := e
      have haU : a ∈ U := (hU _ he).1
      have hbU : b ∈ U := (hU _ he).2
      by_cases hab : a = b
      · subst hab
        have hcard : Multiset.card (E.erase (a, a, s)) < n := by rw [← hn]; exact Multiset.card_erase_lt_of_mem he
        have hU' : InU U (E.erase (a, a, s)) := fun e' he' => hU e' (Multiset.mem_of_mem_erase he')
        have hunit' : ∀ e' ∈ E.erase (a, a, s), mu U e'.1 e'.2.1 = 0 := fun e' he' => hunit e' (Multiset.mem_of_mem_erase he')
        have hF' : FRel U (E.erase (a, a, s)) := FRel_erase_zero hF he (fun w _ => by simp [th_self])
        have h1 := ih _ hcard (E.erase (a, a, s)) rfl hU' hunit' hF' g hg
        have hga : g a a = 0 := by have := hg.1 a haU a haU; linarith
        rw [← Multiset.cons_erase he, Fsum_cons, h1]
        simp [hga]
      · have hmu : mu U a b = 0 := hunit _ he
        have hE : (Multiset.filter (Same a b) E) + (Multiset.filter (fun e => ¬ Same a b e) E) = E :=
          Multiset.filter_add_not (Same a b) E
        have hT : (((E.filter (Same a b))).map (fun e => e.2.2 * sgn a e)).sum = 0 := hN E a b hU hunit hF haU hbU hab hmu
        have hsameg : ∀ g', IsCochain U g' → Fsum g' (E.filter (Same a b)) = 0 := fun g' hg' => by
          rw [Fsum_same hg' haU hbU hab E, hT, zero_mul]
        have hF' : FRel U (E.filter (fun e => ¬ Same a b e)) := by
          intro w hw
          have h1 := hF w hw
          rw [← hE, Fsum_add, hsameg (th w) (th_isCochain U hw)] at h1
          linarith
        have hU' : InU U (E.filter (fun e => ¬ Same a b e)) := fun e' he' => hU e' (Multiset.mem_of_mem_filter he')
        have hunit' : ∀ e' ∈ E.filter (fun e => ¬ Same a b e), mu U e'.1 e'.2.1 = 0 :=
          fun e' he' => hunit e' (Multiset.mem_of_mem_filter he')
        have hmem : (a, b, s) ∈ E.filter (Same a b) := Multiset.mem_filter.2 ⟨he, Or.inl ⟨rfl, rfl⟩⟩
        have hcard : Multiset.card (E.filter (fun e => ¬ Same a b e)) < n := by
          rw [← hn]
          have hc := congrArg Multiset.card hE
          rw [Multiset.card_add] at hc
          have := Multiset.card_pos_iff_exists_mem.2 ⟨_, hmem⟩
          omega
        have h1 := ih _ hcard (E.filter (fun e => ¬ Same a b e)) rfl hU' hunit' hF' g hg
        rw [← hE, Fsum_add, hsameg g hg, h1]
        ring

/-- **Chain theorem** (conditional on the analytic step `NetZero`): a chain satisfying the original relation `FRel` annihilates every cochain. -/
theorem chain_zero (U : Finset Plane) (hN : NetZero U) :
    ∀ (E : Multiset Edge), InU U E → FRel U E → ∀ g, IsCochain U g → Fsum g E = 0 := by
  have key : ∀ (m : ℕ) (E : Multiset Edge), Mtot U E = m → InU U E → FRel U E → ∀ g, IsCochain U g → Fsum g E = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro E hm hU hF g hg
      by_cases hall : ∀ e ∈ E, mu U e.1 e.2.1 = 0
      · exact unit_case U hN _ E rfl hU hall hF g hg
      · push Not at hall
        obtain ⟨⟨a, b, s⟩, he, hpos⟩ := hall
        have haU : a ∈ U := (hU _ he).1
        have hbU : b ∈ U := (hU _ he).2
        obtain ⟨x, hx⟩ : ∃ x, x ∈ U.filter (fun x => x ≠ a ∧ x ≠ b ∧ x ∈ openSegment ℝ a b) := by
          have h0 : 0 < (U.filter (fun x => x ≠ a ∧ x ≠ b ∧ x ∈ openSegment ℝ a b)).card := Nat.pos_of_ne_zero hpos
          exact Finset.card_pos.mp h0
        simp only [Finset.mem_filter] at hx
        obtain ⟨hxU, hxa, hxb, hxseg⟩ := hx
        have hE : (a, b, s) ::ₘ E.erase (a, b, s) = E := Multiset.cons_erase he
        have hsum : ∀ g', IsCochain U g' →
            Fsum g' ((a, x, s) ::ₘ (x, b, s) ::ₘ E.erase (a, b, s)) = Fsum g' E := by
          intro g' hg'
          have h := Fsum_cochain_split hg' haU hbU hxU hxseg (E.erase (a, b, s)) (s := s)
          rw [hE] at h
          exact h
        have hU' : InU U ((a, x, s) ::ₘ (x, b, s) ::ₘ E.erase (a, b, s)) := by
          intro e' he'
          simp only [Multiset.mem_cons] at he'
          rcases he' with rfl | rfl | he'
          · exact ⟨haU, hxU⟩
          · exact ⟨hxU, hbU⟩
          · exact hU e' (Multiset.mem_of_mem_erase he')
        have hF' : FRel U ((a, x, s) ::ₘ (x, b, s) ::ₘ E.erase (a, b, s)) := by
          intro w hw
          rw [hsum (th w) (th_isCochain U hw)]
          exact hF w hw
        have hMt : Mtot U E = mu U a b + Mtot U (E.erase (a, b, s)) := by
          have h := Mtot_cons U (a, b, s) (E.erase (a, b, s))
          rw [hE] at h
          exact h
        have hMt' : Mtot U ((a, x, s) ::ₘ (x, b, s) ::ₘ E.erase (a, b, s)) = mu U a x + (mu U x b + Mtot U (E.erase (a, b, s))) := by
          rw [Mtot_cons, Mtot_cons]
        have hlt : Mtot U ((a, x, s) ::ₘ (x, b, s) ::ₘ E.erase (a, b, s)) < m := by
          have := mu_split U hxseg hxa hxb hxU
          rw [hMt']
          rw [← hm, hMt]
          omega
        rw [← hsum g hg]
        exact ih _ hlt _ rfl hU' hF' g hg
  intro E hU hF g hg
  exact key _ E rfl hU hF g hg

end Erdos634.Draft.Wk27L12Chain

#print axioms Erdos634.Draft.Wk27L12Chain.th_isCochain
#print axioms Erdos634.Draft.Wk27L12Chain.mu_split
#print axioms Erdos634.Draft.Wk27L12Chain.chain_zero
