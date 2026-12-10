import Mathlib
import Erdos634.Draft.LaczFormal23I

/-!
# Wk24L6Print: Laczkovich, Combinatorica 10 (1990), Lemma 6 in the printed form (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 6, p. 287, formula (5)), Beeson-Zhang.

Printed Lemma 6: "Let A be a triangle with angles alpha_i (i = 1,2,3).  Let the vertices of A be V_i = (a_i, b_i) and let F be a field containing the numbers
a_i, b_i.  Suppose that phi : F -> R is a real isomorphism of F and let Phi (x, y) = (phi(x), phi(y)).  Let A' denote the triangle with vertices Phi(V_i), and alpha'_i
the corresponding angles of A'.  Let eps = 1 if Phi does not change the orientation of A, and eps = -1 otherwise.  Then cot alpha'_i = eps * phi(cot alpha_i) (i = 1,2,3)."

DIFFERENCE from the existing `L23I.lcot_conj` (the packaging the read named): that theorem takes two embeddings `iota, psi` of an abstract field and the cotangent `e in F`
as a HYPOTHESIS (`iota e = cot`).  Here `F` is a subfield of `R` (so `iota` is the inclusion, as printed), `phi : F ->+* R`, and the statement DERIVES that `cot alpha_i` lies in `F`
(the print's formula (5): `cot alpha_1 = (dot product) / (cross product)` of the edge vectors, an element of `F`), then states `cot alpha'_i = eps * phi(cot alpha_i)` with
`eps` read off the orientation as printed: `eps = 1` iff `det A * det A' > 0` (Phi does not change the orientation), else `-1`.
`phi` injective is automatic (a ring hom out of a field); `A'` is a genuine triangle (`T'` is a `Tri`, hence nondegenerate).
Hypotheses are satisfiable: `lemma6_witness` (F = the whole of R, phi the inclusion; eps = 1).  A witness with `eps = -1` needs a field with an orientation-reversing
real embedding (for instance `Q(sqrt 2)` with the conjugation); it is not built here (the abstract-field theorem `lcot_conj` already carries `eps = psi p / |psi p|` with both signs).
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Laczkovich.L23I

namespace Erdos634.Draft.Wk24L6Print

/-- the orientation sign of the printed Lemma 6: `1` iff `Phi` does not change the orientation of `A`. -/
noncomputable def eps (T T' : Tri) : ℝ := if 0 < T.det * T'.det then 1 else -1

/-- the core: with `p` the `iota`-positive determinant (up to sign), the cotangent `e = dot / p` lies in `F` and the conjugate cotangent is `psi e * sign(psi p)`. -/
theorem core (F : Subfield ℝ) (φ : F →+* ℝ) (T T' : Tri) (c : Fin 3 → Fin 2 → F)
    (hT : ∀ k v, T.pts k v = F.subtype (c k v)) (hT' : ∀ k v, T'.pts k v = φ (c k v)) (k : Fin 3)
    (p : F) (hp : 0 < F.subtype p) (hdet : detc c = p ∨ detc c = -p) :
    ∃ e : F, (e : ℝ) = lcot (angleAt T k) ∧ lcot (angleAt T' k) = φ e * (φ p / |φ p|) := by
  have hp0 : p ≠ 0 := by
    intro h; rw [h, map_zero] at hp; exact lt_irrefl _ hp
  have habs : |F.subtype (detc c)| = F.subtype p := by
    rcases hdet with h | h
    · rw [h]; exact abs_of_pos hp
    · rw [h, map_neg, abs_neg]; exact abs_of_pos hp
  have hev : F.subtype (dotc c k / p) = lcot (angleAt T k) := by
    have h1 := lcot_angleAt_coords F.subtype T c hT k
    rw [habs] at h1
    rw [h1, map_div₀]
  exact ⟨dotc c k / p, hev, lcot_conj F.subtype φ T T' c hT hT' p hp hdet k (dotc c k / p) hev⟩

/-- **Printed Laczkovich Lemma 6.** -/
theorem lemma6 (F : Subfield ℝ) (φ : F →+* ℝ) (T T' : Tri) (c : Fin 3 → Fin 2 → F)
    (hT : ∀ k v, T.pts k v = (c k v : ℝ)) (hT' : ∀ k v, T'.pts k v = φ (c k v)) (k : Fin 3) :
    ∃ e : F, (e : ℝ) = lcot (angleAt T k) ∧ lcot (angleAt T' k) = eps T T' * φ e := by
  have hTι : ∀ k v, T.pts k v = F.subtype (c k v) := hT
  have hd := Erdos634.H1hCT.detc_ne_of_coords F.subtype T c hTι
  have hdT : T.det = F.subtype (detc c) := Erdos634.H1hCT.det_of_coords F.subtype T c hTι
  have hdT' : T'.det = φ (detc c) := Erdos634.H1hCT.det_of_coords φ T' c hT'
  have hι0 : F.subtype (detc c) ≠ 0 := fun h => hd (F.subtype.injective (by rw [h, map_zero]))
  have hφ0 : φ (detc c) ≠ 0 := fun h => hd (φ.injective (by rw [h, map_zero]))
  unfold eps
  rw [hdT, hdT']
  rcases lt_or_gt_of_ne hι0 with hneg | hpos
  · -- orientation of A negative: p = -detc
    obtain ⟨e, he, hl⟩ := core F φ T T' c hTι hT' k (-detc c) (by rw [map_neg]; linarith) (Or.inr (by ring))
    refine ⟨e, he, ?_⟩
    rw [hl, map_neg]
    by_cases hy : 0 < φ (detc c)
    · have : ¬ (0 < F.subtype (detc c) * φ (detc c)) := by nlinarith
      rw [if_neg this, abs_neg, abs_of_pos hy]
      field_simp
    · have hy' : φ (detc c) < 0 := lt_of_le_of_ne (not_lt.mp hy) hφ0
      have : 0 < F.subtype (detc c) * φ (detc c) := by nlinarith
      rw [if_pos this, abs_neg, abs_of_neg hy']
      field_simp
  · obtain ⟨e, he, hl⟩ := core F φ T T' c hTι hT' k (detc c) hpos (Or.inl rfl)
    refine ⟨e, he, ?_⟩
    rw [hl]
    by_cases hy : 0 < φ (detc c)
    · have : 0 < F.subtype (detc c) * φ (detc c) := mul_pos hpos hy
      rw [if_pos this, abs_of_pos hy]
      field_simp
    · have hy' : φ (detc c) < 0 := lt_of_le_of_ne (not_lt.mp hy) hφ0
      have : ¬ (0 < F.subtype (detc c) * φ (detc c)) := by nlinarith
      rw [if_neg this, abs_of_neg hy']
      field_simp

/-- witness: `F = R`, `phi` the inclusion, the triangle `(0,0), (1,0), (0,1)`; every hypothesis of `lemma6` holds (`eps = 1`). -/
theorem det_unit : Erdos634.CertCoord.det3 0 0 1 0 0 1 ≠ 0 := by
  unfold Erdos634.CertCoord.det3; norm_num

noncomputable def Tunit : Tri := Erdos634.CertCoord.mkTri 0 0 1 0 0 1 det_unit

theorem lemma6_witness : ∃ (F : Subfield ℝ) (φ : F →+* ℝ) (T T' : Tri) (c : Fin 3 → Fin 2 → F),
    (∀ k v, T.pts k v = (c k v : ℝ)) ∧ (∀ k v, T'.pts k v = φ (c k v)) ∧ eps T T' = 1 ∧
    ∀ k : Fin 3, ∃ e : F, (e : ℝ) = lcot (angleAt T k) ∧ lcot (angleAt T' k) = eps T T' * φ e := by
  have he : eps Tunit Tunit = 1 := by
    unfold eps
    rw [if_pos (mul_self_pos.mpr Tunit.det_ne_zero)]
  have hT : ∀ k v, Tunit.pts k v = (((⟨Tunit.pts k v, Subfield.mem_top _⟩ : (⊤ : Subfield ℝ)) : ℝ)) := fun k v => rfl
  have hT' : ∀ k v, Tunit.pts k v = (Subfield.subtype ⊤) (⟨Tunit.pts k v, Subfield.mem_top _⟩ : (⊤ : Subfield ℝ)) := fun k v => rfl
  refine ⟨⊤, Subfield.subtype ⊤, Tunit, Tunit, fun k v => ⟨Tunit.pts k v, Subfield.mem_top _⟩, hT, hT', he, fun k => ?_⟩
  exact lemma6 ⊤ (Subfield.subtype ⊤) Tunit Tunit (fun k v => ⟨Tunit.pts k v, Subfield.mem_top _⟩) hT hT' k

end Erdos634.Draft.Wk24L6Print

#print axioms Erdos634.Draft.Wk24L6Print.core
#print axioms Erdos634.Draft.Wk24L6Print.lemma6
#print axioms Erdos634.Draft.Wk24L6Print.lemma6_witness
