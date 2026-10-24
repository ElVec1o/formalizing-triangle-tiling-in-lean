import Erdos634.Draft.BeesonL72I

/-!
# Beeson 1206.1974 v7, Lemma 7.2, in-degree: the spokes of every other sector lie in the closed half-plane opposite to a straight sector

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

`spoke_closed_half`: for sectors with pairwise disjoint open cones, `T` straight (`q T` a positive multiple of `-p T`) and `x != T`: both spokes of `x`
satisfy `crs (p T) spoke <= 0` (the open cone of `x` lies in the closed half-plane `crs (p T) z <= 0`, `other_in_closed_half`, and a spoke is a limit of
points of the open cone: `zminus (q x) eps`, `zplus (p x) eps`).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL72

theorem spoke_closed_half {ι : Type*} {p q : ι → V2} (hok : ∀ s, SecOK (p s) (q s))
    (hdis : ∀ s t, s ≠ t → ∀ z, ¬ (inInt (p s) (q s) z ∧ inInt (p t) (q t) z))
    {T x : ι} (hxT : x ≠ T) (hT : Par (q T) (-(p T).1, -(p T).2)) :
    crs (p T) (p x) ≤ 0 ∧ crs (p T) (q x) ≤ 0 := by
  constructor
  · by_contra h
    rw [not_le] at h
    obtain ⟨δ, hδ, H⟩ := plus_ray_int (hok x)
    have e : ∀ ε, crs (p T) (zplus (p x) ε) = crs (p T) (p x) + ε * dt (p T) (p x) := by
      intro ε; unfold crs dt zplus; ring
    obtain ⟨δ2, hδ2, H2⟩ := affine_pos_small (crs (p T) (p x)) (dt (p T) (p x)) h
    set ε := min δ δ2 / 2 with hε
    have hε0 : 0 < ε := by positivity
    have h1 : ε < δ := by have := min_le_left δ δ2; linarith
    have h2 : ε < δ2 := by have := min_le_right δ δ2; linarith
    have := other_in_closed_half hdis hxT hT (H ε hε0 h1)
    rw [e] at this
    have := H2 ε hε0 h2
    linarith
  · by_contra h
    rw [not_le] at h
    obtain ⟨δ, hδ, H⟩ := minus_ray_int (hok x)
    have e : ∀ ε, crs (p T) (zminus (q x) ε) = crs (p T) (q x) + ε * (-(dt (p T) (q x))) := by
      intro ε; unfold crs dt zminus; ring
    obtain ⟨δ2, hδ2, H2⟩ := affine_pos_small (crs (p T) (q x)) (-(dt (p T) (q x))) h
    set ε := min δ δ2 / 2 with hε
    have hε0 : 0 < ε := by positivity
    have h1 : ε < δ := by have := min_le_left δ δ2; linarith
    have h2 : ε < δ2 := by have := min_le_right δ δ2; linarith
    have := other_in_closed_half hdis hxT hT (H ε hε0 h1)
    rw [e] at this
    have := H2 ε hε0 h2
    linarith

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.spoke_closed_half
