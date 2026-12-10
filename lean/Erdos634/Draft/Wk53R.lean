import Erdos634.Draft.Wk53Q

/-!
# Wk53R: DCG 19 LEMMA 8, unconditional (counterclockwise, clockwise, and the print's form with "angle in (0, 2 pi), != pi")

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8
(the vertex deletion step and the induction on `N` as printed; the corpus layers of Lemma 7 (`Wk52.lemma7`), the frame/angle tools of Wk50, the winding layer `SP` of Wk51).
* `rotG`: the labelled polygon listed from another vertex (same region, same `mu`); `delStep`: `DelStep gamma delta` for every `gamma, delta` with the standing hypotheses.
* **`lemma8`** : `Lemma8Stmt gamma delta` for all real `gamma, delta` (hypotheses `0 < gamma`, `0 < delta`, `gamma + delta = pi`, `gamma != pi/2` inside the statement).
* `lemma8_print`: the print's form: a counterclockwise `SimpleLoop` whose interior angles `intAngle` lie in `(0, 2 pi)`, `!= pi` (a polygon's angles), `= p_j delta + r_j gamma` with `sum p = sum r`.
* `lemma8_cw`: the same for clockwise listings (`intAngleCW`), by reversal (`Wk49F`).
-/

namespace Erdos634.Draft.Wk53

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk49
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)

/-- the labelled polygon listed from the vertex `s` -/
noncomputable def rotG {γ δ : ℝ} (A : PolyG γ δ) (s : Fin A.N) : PolyG γ δ where
  N := A.N
  inst := A.inst
  P := rotLoop A.P s
  ccw := by
    have h := A.ccw
    have := Erdos634.Draft.Wk25Shoe.shoe_rot A.P.v s
    show 0 < shoe (fun i => A.P.v (i + s))
    rw [this]; exact h
  p := fun j => A.p (j + s)
  r := fun j => A.r (j + s)
  ang := fun j => by
    show intAngle (fun i => A.P.v (i + s)) j = _
    rw [intAngle_rot]; exact A.ang (j + s)
  pne := fun j => A.pne (j + s)
  bal := by
    rw [Fintype.sum_equiv (Equiv.addRight s) (fun j => A.p (j + s)) A.p (fun j => rfl),
      Fintype.sum_equiv (Equiv.addRight s) (fun j => A.r (j + s)) A.r (fun j => rfl)]
    exact A.bal

theorem rotG_mu {γ δ : ℝ} (A : PolyG γ δ) (s : Fin A.N) : (rotG A s).mu = A.mu := by
  unfold PolyG.mu
  exact Fintype.sum_equiv (Equiv.addRight s) _ _ (fun j => rfl)

theorem rotG_region {γ δ : ℝ} (A : PolyG γ δ) (s : Fin A.N) : loopRegion (rotG A s).P = loopRegion A.P :=
  loopRegion_rot A.P s

theorem rotG_p0 {γ δ : ℝ} (A : PolyG γ δ) (s : Fin A.N) : (rotG A s).p 0 = A.p s := by
  have : ((0 : Fin A.N) + s) = s := zero_add s
  exact congrArg A.p this

theorem rotG_r0 {γ δ : ℝ} (A : PolyG γ δ) (s : Fin A.N) : (rotG A s).r 0 = A.r s := by
  have : ((0 : Fin A.N) + s) = s := zero_add s
  exact congrArg A.r this

theorem delStep (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi) (_hne : γ ≠ Real.pi / 2) : DelStep γ δ := by
  rintro A ⟨j, hdj, hltj⟩
  have hd0 : ¬ Des ((rotG A j).p 0) ((rotG A j).r 0) := by
    rw [rotG_p0, rotG_r0]; exact hdj
  have hlt0 : (rotG A j).r 0 < (rotG A j).p 0 := by
    rw [rotG_p0, rotG_r0]; exact hltj
  obtain ⟨A', hmu, htr⟩ := delStep_core hγ hδ hs (rotG A j).P (rotG A j).ccw (rotG A j).p (rotG A j).r (rotG A j).ang (rotG A j).pne
    (rotG A j).bal hd0 hlt0
  refine ⟨A', ?_, fun h => ?_⟩
  · have e : (rotG A j).mu = A.mu := rotG_mu A j
    unfold PolyG.mu at e hmu ⊢
    rw [← e]; exact hmu
  · obtain ⟨k, hk⟩ := htr h
    exact ⟨k, by rw [← rotG_region A j]; exact hk⟩

/-- **DCG 19 (1998), Lemma 8 (counterclockwise listing, labelled form), unconditional.** -/
theorem lemma8 (γ δ : ℝ) : Lemma8Stmt γ δ :=
  lemma8_of_step (fun γ δ hγ hδ hs hne => delStep γ δ hγ hδ hs hne) γ δ

/-- **Lemma 8, the print's form.**  The angles of a polygon are in `(0, 2 pi)` and differ from `pi` (a true vertex); then `p_j != r_j` is automatic. -/
theorem lemma8_print (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi) (hne : γ ≠ Real.pi / 2) {n : ℕ} [NeZero n]
    (P : SimpleLoop n) (hccw : 0 < shoe P.v) (p r : Fin n → ℕ) (hang : ∀ j, intAngle P.v j = (p j : ℝ) * δ + (r j : ℝ) * γ)
    (hbal : ∑ j, p j = ∑ j, r j) (hpos : ∀ j, 0 < intAngle P.v j) (hpi : ∀ j, intAngle P.v j ≠ Real.pi) :
    ∃ k, TrapDec γ δ (loopRegion P) k := by
  have hpne : ∀ j, p j ≠ r j := by
    intro j hpr
    have h2 : intAngle P.v j < 2 * Real.pi := by
      rw [intAngle_eq]
      exact intAngle3_lt_two_pi _ _ _ (by
        have := ne_succ P hccw (j - 1)
        rw [sub_add_cancel] at this
        exact this) (ne_succ P hccw j).symm
    have h0 := hpos j
    have h1 := hang j
    have hπ := hpi j
    rw [hpr] at h1
    have e : intAngle P.v j = (r j : ℝ) * Real.pi := by rw [h1]; nlinarith
    rcases (by omega : r j = 0 ∨ r j = 1 ∨ 2 ≤ r j) with h | h | h
    · rw [e, h] at h0; simp at h0
    · rw [e, h] at hπ; simp at hπ
    · have : (2 : ℝ) ≤ (r j : ℝ) := by exact_mod_cast h
      nlinarith [Real.pi_pos]
  exact lemma8 γ δ hγ hδ hs hne ⟨n, inferInstance, P, hccw, p, r, hang, hpne, hbal⟩

/-! ### clockwise listings -/

/-- labelled polygon, clockwise listing -/
structure PolyGCW (γ δ : ℝ) where
  N : ℕ
  inst : NeZero N
  P : @SimpleLoop N inst
  cw : @shoe N inst P.v < 0
  p : Fin N → ℕ
  r : Fin N → ℕ
  ang : ∀ j, @intAngleCW N inst P.v j = (p j : ℝ) * δ + (r j : ℝ) * γ
  pne : ∀ j, p j ≠ r j
  bal : ∑ j, p j = ∑ j, r j

attribute [instance] PolyGCW.inst

/-- **Lemma 8 for clockwise listings.** -/
theorem lemma8_cw (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi) (hne : γ ≠ Real.pi / 2) (B : PolyGCW γ δ) :
    ∃ k, TrapDec γ δ (loopRegion B.P) k := by
  let A : PolyG γ δ :=
    { N := B.N
      inst := B.inst
      P := revLoop B.P
      ccw := by
        have e : shoe (revLoop B.P).v = - shoe B.P.v := Erdos634.Draft.Wk25Shoe.shoe_rev B.P.v
        rw [e]; have := B.cw; linarith
      p := fun j => B.p (-j)
      r := fun j => B.r (-j)
      ang := fun j => by rw [intAngle_rev]; exact B.ang (-j)
      pne := fun j => B.pne (-j)
      bal := by
        rw [Fintype.sum_equiv (Equiv.neg _) (fun j => B.p (-j)) B.p (fun j => rfl),
          Fintype.sum_equiv (Equiv.neg _) (fun j => B.r (-j)) B.r (fun j => rfl)]
        exact B.bal }
  obtain ⟨k, hk⟩ := lemma8 γ δ hγ hδ hs hne A
  exact ⟨k, by rwa [← Erdos634.Draft.Wk47I.loopRegion_rev B.P]⟩

end Erdos634.Draft.Wk53
