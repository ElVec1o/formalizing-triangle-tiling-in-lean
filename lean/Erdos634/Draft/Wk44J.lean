import Mathlib

/-!
# Wk44J: the real subfield on which a complex embedding is real-valued (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 14, p. 292: "the restriction of `phi` to the field `F(cot alpha, cot beta, cot gamma)` is real").

`real_part_hom`: for a subfield `S` of `C` and a ring homomorphism `sigma : S -> C`, the set `F` of real numbers `r` with `r in S` and `sigma r` real is a subfield of `R`, and `phi r = Re (sigma r)` is a ring
homomorphism `F -> R` with `(phi r : C) = sigma r`.
-/

namespace Erdos634.Draft.Wk44J

theorem real_part_hom (S : Subfield ℂ) (σ : S →+* ℂ) :
    ∃ (F : Subfield ℝ) (φ : F →+* ℝ), (∀ r : ℝ, r ∈ F ↔ ∃ h : (r : ℂ) ∈ S, (σ ⟨(r : ℂ), h⟩).im = 0) ∧
      ∀ (r : ℝ) (h : (r : ℂ) ∈ S) (hF : r ∈ F), ((φ ⟨r, hF⟩ : ℝ) : ℂ) = σ ⟨(r : ℂ), h⟩ := by
  classical
  let S' : Subfield ℂ := Subfield.map S.subtype (Subfield.comap σ Complex.ofRealHom.fieldRange)
  let F : Subfield ℝ := S'.comap Complex.ofRealHom
  have hmem : ∀ r : ℝ, r ∈ F ↔ ∃ h : (r : ℂ) ∈ S, (σ ⟨(r : ℂ), h⟩).im = 0 := by
    intro r
    constructor
    · intro hr
      obtain ⟨w, hw, hwr⟩ := Subfield.mem_map.mp hr
      have hwS : (r : ℂ) ∈ S := by
        have : (w : ℂ) = (r : ℂ) := hwr
        rw [← this]; exact w.2
      refine ⟨hwS, ?_⟩
      have hw' : σ w ∈ Complex.ofRealHom.fieldRange := hw
      obtain ⟨s, hs⟩ := hw'
      have e : (⟨(r : ℂ), hwS⟩ : S) = w := Subtype.ext (by simpa using hwr.symm)
      rw [e, ← hs]
      simp
    · rintro ⟨h, him⟩
      refine Subfield.mem_map.mpr ⟨⟨(r : ℂ), h⟩, ?_, rfl⟩
      show σ ⟨(r : ℂ), h⟩ ∈ Complex.ofRealHom.fieldRange
      refine ⟨(σ ⟨(r : ℂ), h⟩).re, ?_⟩
      apply Complex.ext <;> simp [him]
  have hS : ∀ r : F, ((r : ℝ) : ℂ) ∈ S := fun r => ((hmem r.1).mp r.2).choose
  have hIm : ∀ r : F, (σ ⟨((r : ℝ) : ℂ), hS r⟩).im = 0 := fun r => ((hmem r.1).mp r.2).choose_spec
  have hadd : ∀ (a b : ℝ) (ha : (a : ℂ) ∈ S) (hb : (b : ℂ) ∈ S) (hab : ((a + b : ℝ) : ℂ) ∈ S),
      σ ⟨((a + b : ℝ) : ℂ), hab⟩ = σ ⟨(a : ℂ), ha⟩ + σ ⟨(b : ℂ), hb⟩ := by
    intro a b ha hb hab
    rw [← map_add]; congr 1; apply Subtype.ext; push_cast; rfl
  have hmul : ∀ (a b : ℝ) (ha : (a : ℂ) ∈ S) (hb : (b : ℂ) ∈ S) (hab : ((a * b : ℝ) : ℂ) ∈ S),
      σ ⟨((a * b : ℝ) : ℂ), hab⟩ = σ ⟨(a : ℂ), ha⟩ * σ ⟨(b : ℂ), hb⟩ := by
    intro a b ha hb hab
    rw [← map_mul]; congr 1; apply Subtype.ext; push_cast; rfl
  have hone : ∀ (h : (((1 : ℝ)) : ℂ) ∈ S), σ ⟨(((1 : ℝ)) : ℂ), h⟩ = 1 := by
    intro h
    have : (⟨(((1 : ℝ)) : ℂ), h⟩ : S) = 1 := Subtype.ext (by simp)
    rw [this, map_one]
  have hzero : ∀ (h : (((0 : ℝ)) : ℂ) ∈ S), σ ⟨(((0 : ℝ)) : ℂ), h⟩ = 0 := by
    intro h
    have : (⟨(((0 : ℝ)) : ℂ), h⟩ : S) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
  let φ : F →+* ℝ :=
    { toFun := fun r => (σ ⟨((r : ℝ) : ℂ), hS r⟩).re
      map_one' := by
        show (σ ⟨(((1 : F) : ℝ) : ℂ), hS 1⟩).re = 1
        have := hone (hS 1)
        simp only [OneMemClass.coe_one] at this ⊢
        rw [this]; simp
      map_mul' := by
        intro a b
        show (σ ⟨(((a * b : F) : ℝ) : ℂ), hS (a * b)⟩).re = (σ ⟨((a : ℝ) : ℂ), hS a⟩).re * (σ ⟨((b : ℝ) : ℂ), hS b⟩).re
        have e : σ ⟨(((a * b : F) : ℝ) : ℂ), hS (a * b)⟩ = σ ⟨((a : ℝ) : ℂ), hS a⟩ * σ ⟨((b : ℝ) : ℂ), hS b⟩ :=
          hmul (a : ℝ) (b : ℝ) (hS a) (hS b) (hS (a * b))
        rw [e, Complex.mul_re, hIm a, hIm b]; ring
      map_zero' := by
        show (σ ⟨(((0 : F) : ℝ) : ℂ), hS 0⟩).re = 0
        have := hzero (hS 0)
        simp only [ZeroMemClass.coe_zero] at this ⊢
        rw [this]; simp
      map_add' := by
        intro a b
        show (σ ⟨(((a + b : F) : ℝ) : ℂ), hS (a + b)⟩).re = (σ ⟨((a : ℝ) : ℂ), hS a⟩).re + (σ ⟨((b : ℝ) : ℂ), hS b⟩).re
        have e : σ ⟨(((a + b : F) : ℝ) : ℂ), hS (a + b)⟩ = σ ⟨((a : ℝ) : ℂ), hS a⟩ + σ ⟨((b : ℝ) : ℂ), hS b⟩ :=
          hadd (a : ℝ) (b : ℝ) (hS a) (hS b) (hS (a + b))
        rw [e, Complex.add_re] }
  refine ⟨F, φ, hmem, ?_⟩
  intro r h hF
  have h1 := hIm ⟨r, hF⟩
  show (((σ ⟨((r : ℝ) : ℂ), hS ⟨r, hF⟩⟩).re : ℝ) : ℂ) = σ ⟨(r : ℂ), h⟩
  apply Complex.ext <;> simp [h1]

end Erdos634.Draft.Wk44J

#print axioms Erdos634.Draft.Wk44J.real_part_hom
