import Mathlib
import Erdos634.Draft.Wk68H2

/-!
# Wk68I: DCG 19 Lemma 7 with RATIONAL trapezoids (item 15b, atoms R5c, R6)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 7 (the induction on the number of `00` pairs, the reduction along a side with `m` large trapezoids, the base case);
DCG 48 (2012) p. 334-335 ("one can check ... rational trapezoids").  Beeson-Zhang style winding layer of the corpus.

What is new relative to `Wk52.lemma7` (all geometry of the reduction is reused through the width-rational copy `Wk68R50D .. Wk68R52K`, `bq l g := 3 l`):
* `strip_decR`: the strip of `m` trapezoids is `m` rational trapezoids (legs `l`, long base `3 l`, `l = |V_0 V_1| / m` in `Q u0`).
* `transferR`: `TrapDecR` of the reduced polygon gives `TrapDecR` of `B` with `m` more pieces.
* `redR`: the reduction step on the rational polygons `{A : PolyA // RatSides u0 A.P.v}` (the reduced polygon is again rational: `ratSides_newVF`).
* **`lemma7R`**: for `0 < g`, `0 < d`, `g + d = pi`, `g != pi/2`, `cos g` rational, `u0 > 0` and an admissible polygon with `RatSides u0`, the region is a finite union of RATIONAL symmetric trapezoids.
Witness: the standing witness of Lemma 7, `Wk49.lskewA` (a skew L-hexagon with a reflex vertex), is an `A : PolyA gL dL`; it has irrational sides, so it does NOT witness `lemma7R`'s `RatSides`; `lemma7R_witness` is the rectangle case below.
-/

namespace Erdos634.Draft.Wk68

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49
open Erdos634.Draft.Wk50 Erdos634.Draft.Wk68R50 Erdos634.Draft.Wk68R51 Erdos634.Draft.Wk68R52
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)

theorem strip_decR {γ δ u0 : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) {rc : ℚ}
    (hcos : Real.cos γ = rc) (hu0 : 0 < u0) (hr : RatSides u0 B.P.v) : TrapDecR u0 γ δ (Strip H) m := by
  obtain ⟨hγ, hδ, hsum, hne⟩ := H.std
  have hγ1 : γ < Real.pi := by linarith
  have hsin := Real.sin_pos_of_pos_of_lt_pi hγ hγ1
  obtain ⟨qℓ, hqℓ⟩ := ell_rat (u0 := u0) (B := B) hr H.hm
  have hℓ : 0 < ‖eB B‖ / (m : ℝ) := ell_pos H
  have hqpos : 0 < qℓ := by
    have : (0 : ℝ) < (qℓ : ℝ) * u0 := by rw [← hqℓ]; exact hℓ
    have h' : (0 : ℝ) < qℓ := by
      by_contra hn; push Not at hn; nlinarith
    exact_mod_cast h'
  have hrc : rc ≤ 1 := by
    have := Real.cos_le_one γ
    rw [hcos] at this
    exact_mod_cast this
  have hell : ell B m = (qℓ : ℝ) * u0 := hqℓ
  rw [Strip_eq H]
  refine strip_trapDecR (stripS H) (θ := γ) (rc := rc) (qb := 3 * qℓ) (ql := qℓ) (Or.inl rfl) hcos hsin hu0 rfl ?_ ?_ hqpos
    (by positivity) ?_ m
  · show bq (ell B m) γ = _
    unfold bq
    rw [hell]; push_cast; ring
  · show ell B m * Real.sin γ = _
    rw [hell]
  · nlinarith [mul_pos hqpos (show (0 : ℚ) < 3 - 2 * rc by linarith)]

theorem transferR {γ δ u0 : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) {M : ℕ} (hN : B.N = M + 3)
    (hS : SmallOK B m M) (hWA : W01 B.P.v) (hWA' : W01 (newVF B m)) {rc : ℚ} (hcos : Real.cos γ = rc) (hu0 : 0 < u0)
    (hr : RatSides u0 B.P.v) {k : ℕ} (hk : TrapDecR u0 γ δ (Reg (newVF B m)) k) : TrapDecR u0 γ δ (Reg B.P.v) (k + m) := by
  rw [Reg_eq H hN hS hWA hWA']
  exact TrapDecR.union' hk (strip_decR H hcos hu0 hr) (Reg_disjoint H hN hS hWA hWA')

/-- the reduction step for rational polygons -/
theorem redR {γ δ u0 : ℝ} (hStd : Std γ δ) (hu0 : 0 < u0) {rc : ℚ} (hcos : Real.cos γ = rc)
    (A : {A : PolyA γ δ // RatSides u0 A.P.v}) (y : Bool) (t : List Bool)
    (hrot : A.1.cl.IsRotated (false :: true :: y :: t)) :
    ∃ m, 1 ≤ m ∧ ∃ A' : {A : PolyA γ δ // RatSides u0 A.P.v}, A'.1.cl.IsRotated (blk false m ++ (y :: t)) ∧
      ((∃ k, TrapDecR u0 γ δ (loopRegion A'.1.P) k) → ∃ k, TrapDecR u0 γ δ (loopRegion A.1.P) k) := by
  obtain ⟨hγ, hδ, hsum, hne⟩ := hStd
  obtain ⟨s, hs⟩ := exists_normalized A.1 (false :: true :: y :: t) hrot
  set B := rotPoly A.1 s with hB
  have hrB : RatSides u0 B.P.v := ratSides_rot A.1 s A.2
  have hcl : B.cl = false :: true :: y :: t := hs
  obtain ⟨M, hN⟩ : ∃ M, B.N = M + 3 := ⟨B.N - 3, by have := four_le B; omega⟩
  obtain ⟨m0, hm0, hP⟩ := simpleNew γ δ B y t ⟨hγ, hδ, hsum, hne⟩ hcl
  obtain ⟨m1, hm1⟩ := exists_small B hN
  obtain ⟨m2, hm2, hR⟩ := redOK_of_large (B := B) (y := y) (t := t) ⟨hγ, hδ, hsum, hne⟩ hcl
  set m := max (max m0 m1) m2 with hm
  have hmm0 : m0 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmm1 : m1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmm2 : m2 ≤ m := le_max_right _ _
  have hm1' : 1 ≤ m := le_trans hm0 hmm0
  have H : RedOK B y t m := hR m hmm2
  have hSm : SmallOK B m M := hm1 m hmm1 hm1'
  obtain ⟨P, hPv, hccw⟩ := hP m hmm0
  have hadm : Adm γ δ P := by
    refine ⟨hccw, fun j => ?_, ?_⟩
    · rw [hPv]; exact newVF_ang_four H j
    · rw [hPv]; exact half_newVF H
  have hratP : RatSides u0 P.v := by rw [hPv]; exact ratSides_newVF H hcos hu0 hrB
  refine ⟨m, hm1', ⟨⟨nn B m, inferInstance, P, hadm⟩, hratP⟩, ?_, ?_⟩
  · show (List.ofFn (cls δ P.v)).IsRotated _
    rw [hPv, cl_newVF H]
  · rintro ⟨k, hk⟩
    have hWB : W01 B.P.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos B.P.three_le B.P (inj_gen B.P B.adm.ccw) B.adm.ccw
    have hWP : W01 P.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos P.three_le P (inj_gen P hccw) hccw
    rw [hPv] at hWP
    have hk' : TrapDecR u0 γ δ (Reg (newVF B m)) k := by
      have : loopRegion P = Reg (newVF B m) := by
        show Reg P.v = _
        rw [hPv]
      rw [← this]; exact hk
    have := transferR H hN hSm hWB hWP hcos hu0 hrB hk'
    refine ⟨k + m, ?_⟩
    have e : loopRegion A.1.P = Reg B.P.v := (rotPoly_region A.1 s).symm
    rw [e]; exact this

/-- **DCG 19 Lemma 7, rational form.** -/
theorem lemma7R {γ δ u0 : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) (hne : γ ≠ Real.pi / 2) (hu0 : 0 < u0)
    {rc : ℚ} (hcos : Real.cos γ = rc) (A : PolyA γ δ) (hr : RatSides u0 A.P.v) :
    ∃ k, TrapDecR u0 γ δ (loopRegion A.P) k := by
  have hS : Std γ δ := ⟨hγ, hδ, hsum, hne⟩
  have := lemma7_skeleton (X := {A : PolyA γ δ // RatSides u0 A.P.v}) (fun A => A.1.cl)
    (fun A => ∃ k, TrapDecR u0 γ δ (loopRegion A.1.P) k)
    (fun A y t h => by
      obtain ⟨m, hm, A', h', hg⟩ := redR hS hu0 hcos A y t h
      exact ⟨m, hm, A', h', hg⟩)
    (fun A _ h0 => base_hyp_R hγ hδ hsum hu0 hcos A.1 h0 A.2) ⟨A, hr⟩ A.bal
  exact this

end Erdos634.Draft.Wk68
