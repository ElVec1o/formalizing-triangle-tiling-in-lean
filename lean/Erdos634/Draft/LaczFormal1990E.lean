import Mathlib
import Erdos634.Draft.LaczFormal1990A
import Erdos634.Draft.LaczFormal1990B
import Erdos634.Draft.H1hCT

/-!
# Laczkovich, Combinatorica 10 (1990), Thm 2 (p.286): rotation + homothety normalization (B3), feed to `H1hCT`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Thm 2; DCG 48 (2012), Lemma 3.9),
Beeson-Zhang.

Laczkovich's general case: K has two vertices (a base vertex `p` and a second vertex `v`) with coordinates in `F`.
A similarity `S(u) = M (u - p)`, `M = [[a, b], [-b, a]]` (rotation + homothety), sends the vertices of the
dissection into `F^2` (the special case, whose input is B1 (abscissas) + B1/B2/ordinate chain
`L1990B.all_ordinates_in_field`).  Then `a, b in F` (`rot_coeffs_in_field`) and every ORIGINAL vertex lies in `F^2`
(`inv_rot_in_field`).  This file:
* `normalize_ab`, `normalize_point`: the two algebraic steps, in frame form;
* `dissection_coords_in_field`: for a `Dissection N`, every tile/target corner is `F.subtype (c ..)` for explicit
  `c` in `F` (these are exactly the hypotheses `hc`, `hcT` of `H1hCT.conj_dissection`);
* `normalized_conj_dissection`: the conclusion of `H1hCT.conj_dissection` (conjugate `Dissection N`).
* witnesses: `F = bot`, `a=1,b=0`, one-tile dissection of the triangle (0,0),(1,0),(0,1).

What is NOT proved: the HYPOTHESIS `hnorm` (that the similarity image of every corner lies in `F^2`) is the output of
B1 (balance / abscissas, `coords_in_field_of_balance`) and B1/B2 (ordinate chains, `all_ordinates_in_field`
with connectivity as hypothesis).  Those geometric inputs remain open; here they are explicit hypotheses.
-/

namespace Erdos634.Laczkovich.L1990E

open Erdos634.Laczkovich.L1990A Erdos634.Laczkovich.L1990B
open Erdos634.Geometry Erdos634.CertCoord

/-- Step 1 (p.286): with `p, v in F^2`, `v != p`, and `S(v) in F^2` for the similarity `S(u) = M(u-p)`,
`M = [[a,b],[-b,a]]`, the entries `a, b` lie in `F`. -/
theorem normalize_ab (F : Subfield ℝ) {a b p₁ p₂ v₁ v₂ : ℝ}
    (hp₁ : p₁ ∈ F) (hp₂ : p₂ ∈ F) (hv₁ : v₁ ∈ F) (hv₂ : v₂ ∈ F)
    (hne : (v₁ - p₁) ^ 2 + (v₂ - p₂) ^ 2 ≠ 0)
    (h₁ : a * (v₁ - p₁) + b * (v₂ - p₂) ∈ F) (h₂ : -b * (v₁ - p₁) + a * (v₂ - p₂) ∈ F) :
    a ∈ F ∧ b ∈ F :=
  rot_coeffs_in_field F (F.sub_mem hv₁ hp₁) (F.sub_mem hv₂ hp₂) hne h₁ h₂

/-- Step 2 (p.286): once `a, b in F`, `a^2+b^2 != 0`, any point `u` with `S(u) in F^2` lies in `F^2`. -/
theorem normalize_point (F : Subfield ℝ) {a b p₁ p₂ x y : ℝ}
    (hp₁ : p₁ ∈ F) (hp₂ : p₂ ∈ F) (ha : a ∈ F) (hb : b ∈ F) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (h₁ : a * (x - p₁) + b * (y - p₂) ∈ F) (h₂ : -b * (x - p₁) + a * (y - p₂) ∈ F) :
    x ∈ F ∧ y ∈ F := by
  have q₁ : a * (x - p₁) - (-b) * (y - p₂) ∈ F := by
    rwa [show a * (x - p₁) - (-b) * (y - p₂) = a * (x - p₁) + b * (y - p₂) by ring]
  have q₂ : (-b) * (x - p₁) + a * (y - p₂) ∈ F := h₂
  obtain ⟨u, w⟩ := inv_rot_in_field F ha (F.neg_mem hb) (by simpa using hab) q₁ q₂
  refine ⟨?_, ?_⟩
  · simpa using F.add_mem u hp₁
  · simpa using F.add_mem w hp₂

/-- Combined: all points whose similarity image is in `F^2` are in `F^2`. -/
theorem normalize_all (F : Subfield ℝ) {a b p₁ p₂ v₁ v₂ : ℝ}
    (hp₁ : p₁ ∈ F) (hp₂ : p₂ ∈ F) (hv₁ : v₁ ∈ F) (hv₂ : v₂ ∈ F)
    (hne : (v₁ - p₁) ^ 2 + (v₂ - p₂) ^ 2 ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (hSv₁ : a * (v₁ - p₁) + b * (v₂ - p₂) ∈ F) (hSv₂ : -b * (v₁ - p₁) + a * (v₂ - p₂) ∈ F)
    {x y : ℝ} (h₁ : a * (x - p₁) + b * (y - p₂) ∈ F) (h₂ : -b * (x - p₁) + a * (y - p₂) ∈ F) :
    x ∈ F ∧ y ∈ F := by
  obtain ⟨ha, hb⟩ := normalize_ab F hp₁ hp₂ hv₁ hv₂ hne hSv₁ hSv₂
  exact normalize_point F hp₁ hp₂ ha hb hab h₁ h₂

/-- All corners of a `Dissection N` (tiles and target) in `F^2`, as the explicit coordinate data of `H1hCT`. -/
theorem dissection_coords_in_field {N : ℕ} (F : Subfield ℝ) (D : Dissection N)
    {a b p₁ p₂ v₁ v₂ : ℝ}
    (hp₁ : p₁ ∈ F) (hp₂ : p₂ ∈ F) (hv₁ : v₁ ∈ F) (hv₂ : v₂ ∈ F)
    (hne : (v₁ - p₁) ^ 2 + (v₂ - p₂) ^ 2 ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (hSv₁ : a * (v₁ - p₁) + b * (v₂ - p₂) ∈ F) (hSv₂ : -b * (v₁ - p₁) + a * (v₂ - p₂) ∈ F)
    (hnorm : ∀ T : Tri, (T = D.target ∨ ∃ i, T = D.tile i) → ∀ k : Fin 3,
      a * (T.pts k 0 - p₁) + b * (T.pts k 1 - p₂) ∈ F ∧ -b * (T.pts k 0 - p₁) + a * (T.pts k 1 - p₂) ∈ F) :
    ∃ (c : Fin N → Fin 3 → Fin 2 → F) (cT : Fin 3 → Fin 2 → F),
      (∀ i k v, (D.tile i).pts k v = F.subtype (c i k v)) ∧ (∀ k v, D.target.pts k v = F.subtype (cT k v)) := by
  have key : ∀ T : Tri, (T = D.target ∨ ∃ i, T = D.tile i) → ∀ k (v : Fin 2), T.pts k v ∈ F := by
    intro T hT k v
    obtain ⟨h₁, h₂⟩ := hnorm T hT k
    obtain ⟨hx, hy⟩ := normalize_all F hp₁ hp₂ hv₁ hv₂ hne hab hSv₁ hSv₂ h₁ h₂
    fin_cases v
    · exact hx
    · exact hy
  refine ⟨fun i k v => ⟨(D.tile i).pts k v, key _ (Or.inr ⟨i, rfl⟩) k v⟩,
    fun k v => ⟨D.target.pts k v, key _ (Or.inl rfl) k v⟩, ?_, ?_⟩
  · intro i k v; rfl
  · intro k v; rfl

/-- **B3 output**: the conclusion of `H1hCT.conj_dissection` from the normalization hypotheses. -/
theorem normalized_conj_dissection {N : ℕ} (F : Subfield ℝ) (D : Dissection N) (ψ : F →+* ℝ)
    {a b p₁ p₂ v₁ v₂ : ℝ}
    (hp₁ : p₁ ∈ F) (hp₂ : p₂ ∈ F) (hv₁ : v₁ ∈ F) (hv₂ : v₂ ∈ F)
    (hne : (v₁ - p₁) ^ 2 + (v₂ - p₂) ^ 2 ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (hSv₁ : a * (v₁ - p₁) + b * (v₂ - p₂) ∈ F) (hSv₂ : -b * (v₁ - p₁) + a * (v₂ - p₂) ∈ F)
    (hnorm : ∀ T : Tri, (T = D.target ∨ ∃ i, T = D.tile i) → ∀ k : Fin 3,
      a * (T.pts k 0 - p₁) + b * (T.pts k 1 - p₂) ∈ F ∧ -b * (T.pts k 0 - p₁) + a * (T.pts k 1 - p₂) ∈ F)
    (P : ℝ) (hP : ∀ i, |(D.tile i).det| = P) (hPT : |D.target.det| = N * P) :
    ∃ (c : Fin N → Fin 3 → Fin 2 → F) (cT : Fin 3 → Fin 2 → F) (D' : Dissection N),
      (∀ i k v, (D.tile i).pts k v = F.subtype (c i k v)) ∧ (∀ k v, D.target.pts k v = F.subtype (cT k v)) ∧
      (∀ i k v, (D'.tile i).pts k v = ψ (c i k v)) ∧ (∀ k v, D'.target.pts k v = ψ (cT k v)) := by
  obtain ⟨c, cT, hc, hcT⟩ := dissection_coords_in_field F D hp₁ hp₂ hv₁ hv₂ hne hab hSv₁ hSv₂ hnorm
  obtain ⟨D', h1, h2⟩ := Erdos634.H1hCT.conj_dissection D F.subtype ψ c cT hc hcT P hP hPT
  exact ⟨c, cT, D', hc, hcT, h1, h2⟩

/-! ## Witness: every hypothesis is satisfiable -/

theorem det_unit : det3 0 0 1 0 0 1 ≠ 0 := by simp [det3]

/-- The unit right triangle. -/
noncomputable def unitTri : Tri := mkTri 0 0 1 0 0 1 det_unit

theorem unitTri_pts (k : Fin 3) (v : Fin 2) :
    unitTri.pts k v = (![![0, 0], ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ℝ) k v := by
  fin_cases k <;> fin_cases v <;> simp [unitTri, mkTri, mkPt_zero, mkPt_one]

/-- The one-tile dissection of `unitTri` by itself. -/
noncomputable def oneTile : Dissection 1 where
  target := unitTri
  tile := fun _ => unitTri
  covers := by
    show (⋃ _ : Fin 1, unitTri.carrier) = unitTri.carrier
    exact Set.iUnion_const _
  interiors_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij

theorem pts_mem_bot (k : Fin 3) (v : Fin 2) : unitTri.pts k v ∈ (⊥ : Subfield ℝ) := by
  rw [unitTri_pts]
  fin_cases k <;> fin_cases v <;> simp [Subfield.zero_mem, Subfield.one_mem]

/-- Witness: `F = bot`, `a = 1`, `b = 0`, `p = (0,0)`, `v = (1,0)`: every hypothesis of
`normalized_conj_dissection` holds, and the conclusion is exhibited. -/
theorem witness_conj :
    ∃ (c : Fin 1 → Fin 3 → Fin 2 → (⊥ : Subfield ℝ)) (cT : Fin 3 → Fin 2 → (⊥ : Subfield ℝ)) (D' : Dissection 1),
      (∀ i k v, (oneTile.tile i).pts k v = (⊥ : Subfield ℝ).subtype (c i k v)) ∧
      (∀ k v, oneTile.target.pts k v = (⊥ : Subfield ℝ).subtype (cT k v)) ∧
      (∀ i k v, (D'.tile i).pts k v = (⊥ : Subfield ℝ).subtype (c i k v)) ∧
      (∀ k v, D'.target.pts k v = (⊥ : Subfield ℝ).subtype (cT k v)) := by
  refine normalized_conj_dissection (⊥ : Subfield ℝ) oneTile (⊥ : Subfield ℝ).subtype
    (a := 1) (b := 0) (p₁ := 0) (p₂ := 0) (v₁ := 1) (v₂ := 0)
    (Subfield.zero_mem _) (Subfield.zero_mem _) (Subfield.one_mem _) (Subfield.zero_mem _)
    (by norm_num) (by norm_num) (by simpa using Subfield.one_mem _) (by simp [Subfield.zero_mem])
    ?_ |unitTri.det| ?_ ?_
  · intro T hT k
    have hT' : ∀ k v, T.pts k v ∈ (⊥ : Subfield ℝ) := by
      rcases hT with rfl | ⟨i, rfl⟩ <;> exact pts_mem_bot
    simpa using And.intro (hT' k 0) (hT' k 1)
  · intro i; rfl
  · simp [oneTile]

end Erdos634.Laczkovich.L1990E
