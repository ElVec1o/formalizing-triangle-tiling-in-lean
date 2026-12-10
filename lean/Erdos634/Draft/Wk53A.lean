import Erdos634.Draft.Wk52K
import Erdos634.Draft.Wk50A

/-!
# Wk53A: labelled polygons of DCG 19 Lemma 8, the measure `mu`, and the induction skeleton (`lemma8_of_step`)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
Print: a polygon with angles `delta_i = p_i delta + r_i gamma` (`p_i, r_i` non-negative integers, `sum p_i = sum r_i`) is decomposable into finitely many trapezoids;
proof by induction on `N = sum over undesirable i of (p_i + r_i)` (undesirable = `(p_i, r_i)` not in `{(1,0),(0,1),(1,2),(2,1)}`), the step deleting a small trapezoid at a vertex with `p_i > r_i`.
* `PolyG gamma delta`: a counterclockwise `SimpleLoop` with LABELS `p, r` whose interior angle (`Wk48E.intAngle`) at `V_j` is `p_j delta + r_j gamma`, `p_j != r_j` (the print's "angle != pi, 2 pi"
  in labelled form: `p = r` means angle `pi` realised as `(1,1)`), `sum p = sum r`.
* `Des`, `PolyG.mu`: desirable labels and the measure of the print.
* `PolyG.toPolyA`: if `mu = 0` the labelled polygon is an admissible polygon of Lemma 7 (`Adm`: the four angle values, `half` from `sum p = sum r`).
* `swapG`: exchanging the roles of `gamma` and `delta` (the print's "by symmetry"), `TrapDec_swap`.
* `DelStep`: the single geometric statement: a polygon with an undesirable vertex with `r_j < p_j` has a successor `A'` with smaller `mu` and `TrapDec A' -> TrapDec A` (print: delete a small trapezoid).
* `lemma8_of_step`: Lemma 8 (`Lemma8Stmt`) follows from `DelStep` for all `(gamma, delta)` with the standing hypotheses, the induction being the printed one.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk38 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk25Shoe (shoe)

/-- labelled polygon of Lemma 8 (counterclockwise listing) -/
structure PolyG (γ δ : ℝ) where
  N : ℕ
  inst : NeZero N
  P : @SimpleLoop N inst
  ccw : 0 < @shoe N inst P.v
  p : Fin N → ℕ
  r : Fin N → ℕ
  ang : ∀ j, @intAngle N inst P.v j = (p j : ℝ) * δ + (r j : ℝ) * γ
  pne : ∀ j, p j ≠ r j
  bal : ∑ j, p j = ∑ j, r j

attribute [instance] PolyG.inst

/-- the desirable labels of the print -/
def Des (p r : ℕ) : Prop := (p = 1 ∧ r = 0) ∨ (p = 0 ∧ r = 1) ∨ (p = 1 ∧ r = 2) ∨ (p = 2 ∧ r = 1)

/-- the print's `N`: the sum of `p_i + r_i` over the undesirable `i` -/
noncomputable def PolyG.mu {γ δ : ℝ} (A : PolyG γ δ) : ℕ := ∑ j, if Des (A.p j) (A.r j) then 0 else A.p j + A.r j

theorem mu_eq_zero {γ δ : ℝ} (A : PolyG γ δ) : A.mu = 0 ↔ ∀ j, Des (A.p j) (A.r j) := by
  unfold PolyG.mu
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h j
    have := h j (Finset.mem_univ _)
    by_contra hd
    rw [if_neg hd] at this
    have h0 : A.p j = 0 ∧ A.r j = 0 := by omega
    exact A.pne j (by omega)
  · intro h j _
    rw [if_pos (h j)]

/-- the angle value of a desirable vertex -/
theorem ang_des {γ δ : ℝ} (hs : γ + δ = Real.pi) (A : PolyG γ δ) (j : Fin A.N) (hd : Des (A.p j) (A.r j)) :
    (A.p j = 1 ∧ A.r j = 0 ∧ intAngle A.P.v j = δ) ∨ (A.p j = 0 ∧ A.r j = 1 ∧ intAngle A.P.v j = γ) ∨
    (A.p j = 1 ∧ A.r j = 2 ∧ intAngle A.P.v j = γ + Real.pi) ∨ (A.p j = 2 ∧ A.r j = 1 ∧ intAngle A.P.v j = δ + Real.pi) := by
  have h := A.ang j
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; refine ⟨h1, h2, ?_⟩; rw [h, h1, h2]; simp
  · right; left; refine ⟨h1, h2, ?_⟩; rw [h, h1, h2]; simp
  · right; right; left; refine ⟨h1, h2, ?_⟩; rw [h, h1, h2]; push_cast; linarith
  · right; right; right; refine ⟨h1, h2, ?_⟩; rw [h, h1, h2]; push_cast; linarith

/-- class bit of a desirable vertex: `cls = true` iff `p - r = 1` -/
theorem cls_des {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi) (hne : γ ≠ Real.pi / 2) (A : PolyG γ δ) (j : Fin A.N)
    (hd : Des (A.p j) (A.r j)) : cls δ A.P.v j = true ↔ (A.p j : ℤ) - A.r j = 1 := by
  have hgd : γ ≠ δ := fun h => hne (by linarith)
  have hpi := Real.pi_pos
  unfold cls
  rcases ang_des hs A j hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · simp [h3, h1, h2]
  · rw [h3, h1, h2]
    constructor
    · intro h
      simp only [decide_eq_true_eq] at h
      rcases h with h | h
      · exact absurd h hgd
      · linarith
    · intro h; simp at h
  · rw [h3, h1, h2]
    constructor
    · intro h
      simp only [decide_eq_true_eq] at h
      rcases h with h | h
      · linarith
      · exact absurd (by linarith : γ = δ) hgd
    · intro h; simp at h
  · simp [h3, h1, h2]

/-- a polygon with `mu = 0` is an admissible polygon of Lemma 7 -/
noncomputable def PolyG.toPolyA {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi) (hne : γ ≠ Real.pi / 2) (A : PolyG γ δ)
    (h0 : A.mu = 0) : PolyA γ δ where
  N := A.N
  inst := A.inst
  P := A.P
  adm :=
    { ccw := A.ccw
      ang := fun j => by
        rcases ang_des hs A j ((mu_eq_zero A).mp h0 j) with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (Or.inr h3))
      half := by
        have hD := (mu_eq_zero A).mp h0
        -- the signed count
        have key : ∀ j : Fin A.N, ((A.p j : ℤ) - A.r j) = if cls δ A.P.v j = true then 1 else -1 := by
          intro j
          by_cases hc : cls δ A.P.v j = true
          · rw [if_pos hc]; exact (cls_des hγ hδ hs hne A j (hD j)).mp hc
          · rw [if_neg hc]
            rcases ang_des hs A j (hD j) with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
            · exact absurd ((cls_des hγ hδ hs hne A j (hD j)).mpr (by rw [h1, h2]; norm_num)) hc
            · rw [h1, h2]; norm_num
            · rw [h1, h2]; norm_num
            · exact absurd ((cls_des hγ hδ hs hne A j (hD j)).mpr (by rw [h1, h2]; norm_num)) hc
        have hsum : ∑ j : Fin A.N, ((A.p j : ℤ) - A.r j) = 0 := by
          rw [Finset.sum_sub_distrib]
          have := A.bal
          have h2 : (∑ j, (A.p j : ℤ)) = ∑ j, (A.r j : ℤ) := by exact_mod_cast this
          rw [h2]; ring
        simp_rw [key] at hsum
        rw [Finset.sum_ite] at hsum
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at hsum
        have hc : (Finset.univ.filter fun j : Fin A.N => cls δ A.P.v j = true).card +
            (Finset.univ.filter fun j : Fin A.N => ¬ cls δ A.P.v j = true).card = A.N := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin A.N)))
            (fun j : Fin A.N => cls δ A.P.v j = true)
          simpa using this
        have e : (Finset.univ.filter fun j : Fin A.N => cls δ A.P.v j = false) =
            (Finset.univ.filter fun j : Fin A.N => ¬ cls δ A.P.v j = true) := by
          ext j; simp
        rw [e]
        omega }

theorem PolyG.toPolyA_region {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi) (hne : γ ≠ Real.pi / 2) (A : PolyG γ δ)
    (h0 : A.mu = 0) : (A.toPolyA hγ hδ hs hne h0).P = A.P := rfl

/-! ### symmetry gamma <-> delta -/

/-- the same polygon with the roles of `gamma` and `delta` exchanged -/
noncomputable def swapG {γ δ : ℝ} (A : PolyG γ δ) : PolyG δ γ where
  N := A.N
  inst := A.inst
  P := A.P
  ccw := A.ccw
  p := A.r
  r := A.p
  ang := fun j => by rw [A.ang j]; ring
  pne := fun j => (A.pne j).symm
  bal := A.bal.symm

theorem swapG_mu {γ δ : ℝ} (A : PolyG γ δ) : (swapG A).mu = A.mu := by
  unfold PolyG.mu
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : Des (A.r j) (A.p j) ↔ Des (A.p j) (A.r j) := by
    unfold Des; constructor <;> intro h <;> omega
  have e1 : (swapG A).p j = A.r j := rfl
  have e2 : (swapG A).r j = A.p j := rfl
  rw [e1, e2]
  by_cases h : Des (A.p j) (A.r j)
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]; ring

theorem isSymTrap_swap {γ δ : ℝ} {S : Set Plane} (h : IsSymTrap γ δ S) : IsSymTrap δ γ S := by
  obtain ⟨O, u, v, b, h', c, hu, hv, huv, hc, hh, hb, ht, hS⟩ := h
  exact ⟨O, u, v, b, h', c, hu, hv, huv, hc.symm, hh, hb, ht, hS⟩

theorem TrapDec_swap {γ δ : ℝ} {S : Set Plane} {n : ℕ} (h : TrapDec γ δ S n) : TrapDec δ γ S n := by
  obtain ⟨F, c, t, u, d⟩ := h
  exact ⟨F, c, fun T hT => isSymTrap_swap (t T hT), u, d⟩

/-! ### the single geometric statement and the induction -/

/-- **DelStep**: a polygon with an undesirable vertex with `r_j < p_j` has a successor with smaller `mu` such that decomposing the successor decomposes the polygon
(print: delete a small trapezoid at `V_j`, one base on the side `V_{j-1} V_j`, angle `delta` at `V_j`). -/
def DelStep (γ δ : ℝ) : Prop :=
  ∀ A : PolyG γ δ, (∃ j, ¬ Des (A.p j) (A.r j) ∧ A.r j < A.p j) →
    ∃ A' : PolyG γ δ, A'.mu < A.mu ∧ ((∃ k, TrapDec γ δ (loopRegion A'.P) k) → ∃ k, TrapDec γ δ (loopRegion A.P) k)

/-- **Lemma 8 (printed statement, counterclockwise listing, labelled form).** -/
def Lemma8Stmt (γ δ : ℝ) : Prop :=
  0 < γ → 0 < δ → γ + δ = Real.pi → γ ≠ Real.pi / 2 → ∀ A : PolyG γ δ, ∃ k, TrapDec γ δ (loopRegion A.P) k

theorem lemma8_of_step (hstep : ∀ γ δ : ℝ, 0 < γ → 0 < δ → γ + δ = Real.pi → γ ≠ Real.pi / 2 → DelStep γ δ) (γ δ : ℝ) : Lemma8Stmt γ δ := by
  intro hγ hδ hs hne
  have key : ∀ n : ℕ, ∀ A : PolyG γ δ, A.mu = n → ∃ k, TrapDec γ δ (loopRegion A.P) k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA
      by_cases h0 : A.mu = 0
      · exact Erdos634.Draft.Wk52.lemma7 γ δ hγ hδ hs hne (A.toPolyA hγ hδ hs hne h0)
      · have hD : ¬ ∀ j, Des (A.p j) (A.r j) := fun h => h0 ((mu_eq_zero A).mpr h)
        push Not at hD
        obtain ⟨j, hj⟩ := hD
        rcases lt_or_gt_of_ne (A.pne j) with hlt | hgt
        · -- r > p : swap the roles of gamma and delta
          have hne' : δ ≠ Real.pi / 2 := fun h => hne (by linarith)
          have hsw := hstep δ γ hδ hγ (by linarith) hne' (swapG A) ⟨j, fun h => hj (by
            have : Des (A.r j) (A.p j) := h
            unfold Des at this ⊢; omega), hlt⟩
          obtain ⟨A'', hmu, htr⟩ := hsw
          obtain ⟨k, hk⟩ := ih (swapG A'').mu (by rw [swapG_mu]; rw [swapG_mu] at hmu; omega) (swapG A'') rfl
          have := htr ⟨k, by
            have := TrapDec_swap hk
            exact this⟩
          obtain ⟨k', hk'⟩ := this
          exact ⟨k', TrapDec_swap hk'⟩
        · obtain ⟨A', hmu, htr⟩ := hstep γ δ hγ hδ hs hne A ⟨j, hj, hgt⟩
          obtain ⟨k, hk⟩ := ih A'.mu (by omega) A' rfl
          exact htr ⟨k, hk⟩
  exact fun A => key A.mu A rfl

end Erdos634.Draft.Wk53
