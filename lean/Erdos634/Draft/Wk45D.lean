import Mathlib
import Erdos634.Draft.Wk45C

/-!
# Wk45D: the coordinatewise extension `Phi` of a real embedding `phi : F -> R` to the plane (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Section 2, the collineation `Phi = (phi, phi)` of `F x F`; Lemma 12; Theorem 5), Beeson-Zhang (corpus machinery).

`phi' phi x = phi x` for `x in F` (and `0` outside); `Phi phi p = (phi' p_0, phi' p_1)`.  On points with coordinates in `F`: `oriP` commutes with `Phi`
(`oriP_Phi`), `Phi` is injective (`Phi_inj`), collinear triples go to collinear triples (`Phi_collinear`), and `Phi` fixes every point whose coordinates `phi` fixes (`Phi_fix`).
-/

namespace Erdos634.Draft.Wk45D

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E

/-- extension of `phi : F -> R` to all of `R` by `0` outside `F` -/
noncomputable def phi' {F : Subfield ℝ} (φ : F →+* ℝ) (x : ℝ) : ℝ := if h : x ∈ F then φ ⟨x, h⟩ else 0

theorem phi'_of_mem {F : Subfield ℝ} (φ : F →+* ℝ) {x : ℝ} (h : x ∈ F) : phi' φ x = φ ⟨x, h⟩ := dif_pos h

/-- the coordinatewise extension to the plane -/
noncomputable def Phi {F : Subfield ℝ} (φ : F →+* ℝ) (p : Plane) : Plane := mkPt (phi' φ (p 0)) (phi' φ (p 1))

/-- both coordinates lie in `F` -/
def InF (F : Subfield ℝ) (p : Plane) : Prop := p 0 ∈ F ∧ p 1 ∈ F

theorem mkPt_eta (p : Plane) : mkPt (p 0) (p 1) = p := by
  ext v
  fin_cases v <;> simp

theorem Phi_coord0 {F : Subfield ℝ} (φ : F →+* ℝ) (p : Plane) : Phi φ p 0 = phi' φ (p 0) := by simp [Phi]
theorem Phi_coord1 {F : Subfield ℝ} (φ : F →+* ℝ) (p : Plane) : Phi φ p 1 = phi' φ (p 1) := by simp [Phi]

theorem Phi_fix {F : Subfield ℝ} (φ : F →+* ℝ) {p : Plane} (hp : InF F p) (h0 : φ ⟨p 0, hp.1⟩ = p 0)
    (h1 : φ ⟨p 1, hp.2⟩ = p 1) : Phi φ p = p := by
  unfold Phi
  rw [phi'_of_mem φ hp.1, phi'_of_mem φ hp.2, h0, h1]
  exact mkPt_eta p

theorem oriP_mem {F : Subfield ℝ} {a b c : Plane} (ha : InF F a) (hb : InF F b) (hc : InF F c) : oriP a b c ∈ F := by
  unfold oriP
  exact F.sub_mem (F.mul_mem (F.sub_mem hb.1 ha.1) (F.sub_mem hc.2 ha.2)) (F.mul_mem (F.sub_mem hb.2 ha.2) (F.sub_mem hc.1 ha.1))

theorem oriP_Phi {F : Subfield ℝ} (φ : F →+* ℝ) {a b c : Plane} (ha : InF F a) (hb : InF F b) (hc : InF F c) :
    oriP (Phi φ a) (Phi φ b) (Phi φ c) = phi' φ (oriP a b c) := by
  let a0 : F := ⟨a 0, ha.1⟩
  let a1 : F := ⟨a 1, ha.2⟩
  let b0 : F := ⟨b 0, hb.1⟩
  let b1 : F := ⟨b 1, hb.2⟩
  let c0 : F := ⟨c 0, hc.1⟩
  let c1 : F := ⟨c 1, hc.2⟩
  have e1 : oriP a b c = (((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) : F) : ℝ) := by
    simp [oriP, a0, a1, b0, b1, c0, c1]
  have hm : oriP a b c ∈ F := oriP_mem ha hb hc
  rw [phi'_of_mem φ hm]
  have e2 : (⟨oriP a b c, hm⟩ : F) = (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) := Subtype.ext e1
  rw [e2, map_sub, map_mul, map_mul, map_sub, map_sub, map_sub, map_sub]
  unfold oriP
  simp only [Phi_coord0, Phi_coord1, phi'_of_mem φ ha.1, phi'_of_mem φ ha.2, phi'_of_mem φ hb.1, phi'_of_mem φ hb.2,
    phi'_of_mem φ hc.1, phi'_of_mem φ hc.2]
  rfl

theorem phi'_zero {F : Subfield ℝ} (φ : F →+* ℝ) : phi' φ 0 = 0 := by
  rw [phi'_of_mem φ F.zero_mem]
  exact map_zero φ

theorem Phi_collinear {F : Subfield ℝ} (φ : F →+* ℝ) {a b c : Plane} (ha : InF F a) (hb : InF F b) (hc : InF F c)
    (h : Collinear ℝ ({a, b, c} : Set Plane)) : Collinear ℝ ({Phi φ a, Phi φ b, Phi φ c} : Set Plane) := by
  have h0 := Erdos634.Draft.Wk27L12Final.oriP_zero_of_collinear h
  apply Erdos634.Draft.Wk27L12Final.collinear_of_oriP_zero
  rw [oriP_Phi φ ha hb hc, h0, phi'_zero]

theorem Phi_inj {F : Subfield ℝ} (φ : F →+* ℝ) {p q : Plane} (hp : InF F p) (hq : InF F q) (h : Phi φ p = Phi φ q) : p = q := by
  have h0 := congrArg (fun x : Plane => x 0) h
  have h1 := congrArg (fun x : Plane => x 1) h
  simp only [Phi_coord0, Phi_coord1, phi'_of_mem φ hp.1, phi'_of_mem φ hp.2, phi'_of_mem φ hq.1, phi'_of_mem φ hq.2] at h0 h1
  have g0 := congrArg Subtype.val (φ.injective h0)
  have g1 := congrArg Subtype.val (φ.injective h1)
  ext v
  fin_cases v
  · exact g0
  · exact g1

end Erdos634.Draft.Wk45D

#print axioms Erdos634.Draft.Wk45D.oriP_Phi
#print axioms Erdos634.Draft.Wk45D.Phi_collinear
#print axioms Erdos634.Draft.Wk45D.Phi_inj
#print axioms Erdos634.Draft.Wk45D.Phi_fix
