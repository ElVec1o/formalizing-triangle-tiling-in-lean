import Mathlib
import Erdos634.Draft.BRPFW4FarRun

/-!
# BRPF W4, session S3: orientation of a row of far tiles from the near row (row_orient_base)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Script port of `_tmp.lean` (gamma = 2alpha tile) to the paper's tile (lattice `lpG`, frame `CtxBase`, fan layer `BRPFW4Fan`).
-/

open scoped Classical
open Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.TilePlacement Erdos634.Draft.SideRun Set
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmDRowFar

variable {N : ℕ} {D : CongruentDissection N}

/-- `row_orient_combB` with the base case given directly -/
theorem row_orient_combB'B (w : ℕ) (T : ℕ → Bool)
    (hmid : ∀ i, i + 1 < w → ∃ m : Cnt, FanB (Cnt.add (Cnt.add (lowA (T i)).cnt (upA (T (i + 1))).cnt) m))
    (h0 : 0 < w → T 0 = true) : ∀ i, i < w → T i = true := by
  have hstep : ∀ i, i + 1 < w → T i = true → T (i + 1) = true := by
    intro i hi hT
    obtain ⟨m, hm⟩ := hmid i hi
    by_contra hF
    have : T (i + 1) = false := by simpa using hF
    rw [hT, this] at hm
    exact no_two_gammaB _ _ m hm ⟨rfl, rfl⟩
  intro i hi
  induction i with
  | zero => exact h0 hi
  | succ k ih => exact hstep k hi (ih (by omega))

section row

variable {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem row_orient_base (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)))
    (hfar : ∀ i : ℕ, i < w → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) ∧
      ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ))
    (hint : ∀ i : ℕ, i + 1 < w → lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∈ interior D.target.carrier)
    (hbase : 0 < w → ∀ (t : Fin N) (k m : Fin 3), k ≠ m →
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (((0 : ℕ) : ℝ) + 1) (ηw w 0) →
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) →
      (∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ)) →
      (D.tile t).localAngle (lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1)) = β) :
    ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i + 1)) := by
  have S := C.S
  have hε := C.e2
  have hlevel : ∀ i : ℕ, (i : ℝ) + ηw w i + 1 = (w : ℝ) := by intro i; unfold ηw; ring
  -- total choices
  have hN0 : 0 < N := D.pos
  have hnear' : ∀ i : ℕ, ∃ t : Fin N, i < w → HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) := by
    intro i
    by_cases h : i < w
    · obtain ⟨t, ht⟩ := hnear i h; exact ⟨t, fun _ => ht⟩
    · exact ⟨⟨0, hN0⟩, fun h' => absurd h' h⟩
  have hfar' : ∀ i : ℕ, ∃ (t : Fin N) (k m : Fin 3), i < w → k ≠ m ∧
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) ∧
      ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) := by
    intro i
    by_cases h : i < w
    · obtain ⟨t, k, m, hx⟩ := hfar i h; exact ⟨t, k, m, fun _ => hx⟩
    · exact ⟨⟨0, hN0⟩, 0, 0, fun h' => absurd h' h⟩
  choose nF hnF using hnear'
  choose tF kF mF hF using hfar'
  have hle' : ∀ i : ℕ, i < w → ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile (tF i)).pts j)
      ≤ -lvG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + ηw w i + 1) := by
    intro i hi j
    rw [hlevel i]; exact (hF i hi).2.2.2 j
  -- the types
  have htype : ∀ i : ℕ, ∃ b : Bool, i < w →
      (D.tile (tF i)).localAngle (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) = angValB α β (lowA b) ∧
      (D.tile (tF i)).localAngle (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) = angValB α β (upA b) := by
    intro i
    by_cases h : i < w
    · obtain ⟨hkm, hk, hm, -⟩ := hF i h
      obtain ⟨b, hb⟩ := far_type C hkm hk hm (hle' i h)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨true, fun h' => absurd h' h⟩
  choose bF hbF using htype
  -- mid fans
  have hmid : ∀ i, i + 1 < w →
      ∃ m : Cnt, FanB (Cnt.add (Cnt.add (lowA (bF i)).cnt (upA (bF (i + 1))).cnt) m) := by
    intro i hi
    have hi' : i < w := by omega
    have ed1 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    have ed2 : ηw w (i + 1) = ηw w i - 1 := by unfold ηw; push_cast; ring
    -- near tiles
    have hn1 := hnF i hi'
    have hn2' := hnF (i + 1) hi
    have hn2 : HasV D (nF (i + 1)) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i - 1))
        (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 2) (ηw w i - 1)) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) :=
      hasV_congr hn2' (lpG_congr (by push_cast; ring) (by rw [ed2]))
        (lpG_congr (by push_cast; ring) (by rw [ed2]))
        (lpG_congr (by push_cast; ring) (by rw [ed2]; ring))
    have heq : ((i + 1 : ℕ) : ℝ) + ηw w (i + 1) + 1 = (i : ℝ) + ηw w i + 1 := by
      rw [ed2]; push_cast; ring
    refine vertexfan_G C (hint i hi) hn1 hn2 (tW := tF i) (tE := tF (i + 1))
      (hle' i hi') (fun j => by have := hle' (i + 1) hi j; rwa [heq] at this) ?_
      (lowA (bF i)) (upA (bF (i + 1))) ((hbF i hi').1) ?_
    · -- distinct far tiles
      obtain ⟨hkm, hk, hm, -⟩ := hF i hi'
      obtain ⟨hkm', hk', hm', -⟩ := hF (i + 1) hi
      refine far_ne_consec C hkm hk hm hkm' ?_ ?_
      · rw [hk']; exact lpG_congr (by push_cast; ring) (by rw [ed2])
      · rw [hm']; exact lpG_congr (by push_cast; ring) (by rw [ed2]; ring)
    · have := (hbF (i + 1) hi).2
      rw [← this]
      congr 1
      exact lpG_congr (by push_cast; ring) (by rw [ed2]; ring)
  -- the base: the top far tile has `β` at `P`, hence is of type `D`
  have hT0 : 0 < w → bF 0 = true := by
    intro hw
    obtain ⟨hkm, hk, hm, -⟩ := hF 0 hw
    have hb := hbase hw (tF 0) (kF 0) (mF 0) hkm hk hm (hF 0 hw).2.2.2
    have hu := (hbF 0 hw).2
    rw [hb] at hu
    by_contra hfalse
    have hf : bF 0 = false := by simpa using hfalse
    rw [hf] at hu
    simp [upA, angValB] at hu
    -- β = γ is impossible
    try linarith [S.hA.hα]
  have hT := row_orient_combB'B w bF hmid hT0
  intro i hi
  refine ⟨tF i, ?_⟩
  obtain ⟨hkm, hk, hm, -⟩ := hF i hi
  refine far_type_D C hkm hk hm (hle' i hi) ?_
  have := (hbF i hi).1
  rw [hT i hi] at this
  rw [this]; simp [lowA]

end row


end Erdos634.Draft.BRPFW4
