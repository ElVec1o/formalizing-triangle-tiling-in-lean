import Erdos634.Draft.BeesonL83G

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP O2: left-maximality of a ray from a back-ray lying in tile interiors (`leftMax_of_back`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`leftMax_of_back`: if points `Q - s d` with arbitrarily small `s > 0` lie in the interior of some tile, then `LeftMax D Q (Q + x d)` for all `x > 0` (an internal segment `[U, R]` through `Q`
would put those points on a tile frontier).  In the application (`Q` the end of a link `P Q`, `PivStrong`: `Q` interior to an edge of a Side-2 tile `T` on the line `PQ`) the ray `d` points into Side 1, so `-d` points into `T`.
-/

open Erdos634.Geometry Erdos634.BeesonFan5 Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL82

namespace Erdos634.Draft.BeesonL83

variable {N : ℕ}

theorem leftMax_of_back (D : Dissection N) {Q d : Plane} (hd : d ≠ 0)
    (hback : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ s < ε ∧ ∃ j, Q + (-s) • d ∈ interior (D.tile j).carrier) :
    ∀ x : ℝ, 0 < x → LeftMax D Q (Q + x • d) := by
  intro x hx ⟨U, hU, hQ⟩
  obtain ⟨α, β, hα, hβ, hαβ, hQeq⟩ := hQ
  set R : Plane := Q + x • d with hR
  have hUeq : U = Q + (-(β * x / α)) • d := by
    ext i
    have h := congrArg (fun p : Plane => p i) hQeq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hR] at h ⊢
    have hb : β = 1 - α := by linarith
    subst hb
    field_simp
    linear_combination h
  set lam : ℝ := β * x / α with hlam
  have hlam0 : 0 < lam := by positivity
  obtain ⟨s, hs0, hsl, j, hj⟩ := hback lam hlam0
  -- the point lies on [U, R]
  have hmem : Q + (-s) • d ∈ segment ℝ U R := by
    have h1 := pt_on_seg (X := U) (v := d) (s := lam + x) (u := lam - s) (by linarith) (by linarith) (by linarith)
    have e1 : U + (lam - s) • d = Q + (-s) • d := by rw [hUeq]; module
    have e2 : U + (lam + x) • d = R := by rw [hUeq, hR]; module
    rwa [e1, e2] at h1
  obtain ⟨i, hi⟩ := hU.2.2.2.1 _ hmem
  have hic : Q + (-s) • d ∈ (D.tile i).carrier := by
    have hcl : IsClosed (D.tile i).carrier := (D.tile i).isCompact.isClosed
    exact hcl.closure_subset_iff.mpr (subset_refl _) (frontier_subset_closure hi)
  by_cases hij : j = i
  · subst hij; exact hi.2 hj
  · exact D.carrier_point_not_interior hic j hij hj

end Erdos634.Draft.BeesonL83

#print axioms Erdos634.Draft.BeesonL83.leftMax_of_back
