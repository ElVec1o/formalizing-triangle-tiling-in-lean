import Erdos634.Draft.LaczFormalDM140T51i15
import Erdos634.Draft.LaczFormalL6Wit2
import Erdos634.Draft.LaczFormal1990Z3
import Erdos634.NormalPosition

/-!
# Laczkovich, Discrete Math. 140 (1995), Theorem 5.3: labelling-free `c(T) = 2`

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

`thm53_cT_isosceles` / `thm53_full` (T53c, T51i15) state the `c(T) = 2` clause only for the apex at vertex 2.  Here
`cSet_relabel : cSet (T.relabel σ) = cSet T` (a dissection only sees the carrier of its target), hence
`thm53_cT_isosceles_any` (apex at any vertex `v`) and `thm53_full_any`.  Witness: `TM3` (30,30,120) relabelled so that the apex
is at `v`, for every `v` (in particular `v = 0, 1`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Laczkovich9

namespace Erdos634.Laczkovich9

/-- re-target a congruent dissection to any triangle with the same carrier. -/
noncomputable def retargetC {N : ℕ} (D : CongruentDissection N) (U : Tri) (h : U.carrier = D.target.carrier) :
    CongruentDissection N where
  toDissection := { target := U, tile := D.tile, covers := D.covers.trans h.symm,
                    interiors_disjoint := D.interiors_disjoint }
  model := D.model
  tiles_congruent := D.tiles_congruent

theorem cSet_carrier_subset (T U : Tri) (h : U.carrier = T.carrier) : cSet U ⊆ cSet T := by
  rintro m ⟨N, D, hD, hm⟩
  exact ⟨N, retargetC D T (by rw [hD]; exact h.symm), rfl, hm⟩

theorem relabel_carrier (T : Tri) (σ : Equiv.Perm (Fin 3)) : (T.relabel σ).carrier = T.carrier :=
  Erdos634.NormalPosition.relabelTri_carrier T σ

theorem cSet_relabel (T : Tri) (σ : Equiv.Perm (Fin 3)) : cSet (T.relabel σ) = cSet T :=
  Set.Subset.antisymm (cSet_carrier_subset T _ (relabel_carrier T σ))
    (cSet_carrier_subset _ T (relabel_carrier T σ).symm)

theorem cT_relabel (T : Tri) (σ : Equiv.Perm (Fin 3)) : cT (T.relabel σ) = cT T := by
  unfold cT; rw [cSet_relabel]

theorem aar (T : Tri) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) : (T.relabel σ).angleAt k = T.angleAt (σ k) :=
  Erdos634.Laczkovich.L1990Z3.angleAt_relabel T σ k

theorem shape_relabel (T : Tri) (σ : Equiv.Perm (Fin 3)) : shape (T.relabel σ) = shape T := by
  rw [shape_perm T σ]
  unfold shape
  simp only [aar]

theorem perm_apex (v : Fin 3) :
    (2 : Fin 3) + (v + 1) = v ∧ (0 : Fin 3) + (v + 1) = v + 1 ∧ (1 : Fin 3) + (v + 1) = v + 2 := by
  revert v; decide

/-- **Thm 5.3, `c(T) = 2` for an isosceles `T` with apex at ANY vertex `v`**, neither right nor equilateral
(`T.angleAt (v+1)` is a base angle). -/
theorem thm53_cT_isosceles_any (T : Tri) (v : Fin 3)
    (hiso : dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2)))
    (hcomm : CommAngles T) (hr : T.angleAt (v + 1) ≠ Real.pi / 4) (he : T.angleAt (v + 1) ≠ Real.pi / 3) :
    cT T = 2 := by
  obtain ⟨h2, h0, h1⟩ := perm_apex v
  set σ : Equiv.Perm (Fin 3) := Equiv.addRight (v + 1) with hσ
  have s2 : σ 2 = v := h2
  have s0 : σ 0 = v + 1 := h0
  have s1 : σ 1 = v + 2 := h1
  have hc : cT (T.relabel σ) = 2 := by
    refine (thm53_cT_isosceles (T.relabel σ) ?_ ?_ ?_ ?_).2
    · simp only [Tri.relabel_pts, s2, s0, s1]; exact hiso
    · intro i j
      obtain ⟨q, hq⟩ := hcomm (σ i) (σ j)
      exact ⟨q, by rw [aar, aar]; exact hq⟩
    · rw [aar, s0]; exact hr
    · rw [aar, s0]; exact he
  rw [cT_relabel] at hc; exact hc

/-- **Thm 5.3 (all clauses), labelling-free `c(T) = 2`.** -/
theorem thm53_full_any (T : Tri) (hcomm : CommAngles T) (hne : ∃ k, T.angleAt k ≠ Real.pi / 3) :
    (Erdos634.Draft.LaczFormal.T51i14.sSet T).Finite ∧ Erdos634.Draft.LaczFormal.T51i14.sT T ≤ 4 ∧
    (cSet T).Finite ∧ cT T ≤ 2 ∧
    ((∀ i j : Fin 3, i ≠ j → T.angleAt i ≠ T.angleAt j) → cT T = 1) ∧
    ((∃ τ : Equiv.Perm (Fin 3), T.angleAt (τ 0) = Real.pi / 4 ∧ T.angleAt (τ 1) = Real.pi / 4 ∧
      T.angleAt (τ 2) = Real.pi / 2) → cT T = 1) ∧
    (∀ v : Fin 3, dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2)) →
      T.angleAt (v + 1) ≠ Real.pi / 4 → T.angleAt (v + 1) ≠ Real.pi / 3 → cT T = 2) := by
  obtain ⟨a, b, c, d, e, f, -⟩ := Erdos634.Draft.LaczFormal.T51i15.thm53_full T hcomm hne
  exact ⟨a, b, c, d, e, f, fun v hi hr he => thm53_cT_isosceles_any T v hi hcomm hr he⟩

/-- the relabelled `(30,30,120)` witness with apex at `v`. -/
noncomputable def witTri (v : Fin 3) : Tri :=
  Erdos634.Draft.LaczFormal.TM3.relabel (Equiv.addRight (2 - v))

/-- **Non-vacuity**: for every `v` (so `v = 0, 1` too) the hypotheses of `thm53_cT_isosceles_any` are satisfied
by `witTri v`, hence `cT (witTri v) = 2`. -/
theorem witness_any (v : Fin 3) :
    dist ((witTri v).pts v) ((witTri v).pts (v + 1)) = dist ((witTri v).pts v) ((witTri v).pts (v + 2)) ∧
    CommAngles (witTri v) ∧ (witTri v).angleAt (v + 1) ≠ Real.pi / 4 ∧ (witTri v).angleAt (v + 1) ≠ Real.pi / 3 ∧
    cT (witTri v) = 2 := by
  have hpi := Real.pi_pos
  obtain ⟨a0, a1, a2⟩ := Erdos634.Draft.LaczFormal.TM3_angles
  have o0 := Erdos634.Draft.LaczFormal.TM3_opp0
  have o1 := Erdos634.Draft.LaczFormal.TM3_opp1
  have hd : dist (Erdos634.Draft.LaczFormal.TM3.pts 2) (Erdos634.Draft.LaczFormal.TM3.pts 0) =
      dist (Erdos634.Draft.LaczFormal.TM3.pts 2) (Erdos634.Draft.LaczFormal.TM3.pts 1) := by
    have e1 : Erdos634.Draft.LaczFormal.TM3.oppLen 1 = dist (Erdos634.Draft.LaczFormal.TM3.pts 2)
        (Erdos634.Draft.LaczFormal.TM3.pts 0) := rfl
    have e0 : Erdos634.Draft.LaczFormal.TM3.oppLen 0 = dist (Erdos634.Draft.LaczFormal.TM3.pts 1)
        (Erdos634.Draft.LaczFormal.TM3.pts 2) := rfl
    rw [← e1, o1, dist_comm, ← e0, o0]
  have hcomm : CommAngles Erdos634.Draft.LaczFormal.TM3 := by
    rw [commAngles_iff]; intro k; fin_cases k
    · exact ⟨1 / 6, by simp [a0]; ring⟩
    · exact ⟨1 / 6, by simp [a1]; ring⟩
    · exact ⟨2 / 3, by simp [a2]; ring⟩
  have key : ∀ v : Fin 3, (2 - v) + v = 2 ∧ (v + 1) + (2 - v) = 0 ∧ (v + 2) + (2 - v) = 1 := by decide
  obtain ⟨k0, k1, k2⟩ := key v
  have hang : (witTri v).angleAt (v + 1) = Real.pi / 6 := by
    unfold witTri
    rw [aar]
    show Erdos634.Draft.LaczFormal.TM3.angleAt ((v + 1) + (2 - v)) = _
    rw [k1]; exact a0
  have hiso : dist ((witTri v).pts v) ((witTri v).pts (v + 1)) = dist ((witTri v).pts v) ((witTri v).pts (v + 2)) := by
    unfold witTri
    simp only [Tri.relabel_pts]
    show dist (Erdos634.Draft.LaczFormal.TM3.pts (v + (2 - v))) (Erdos634.Draft.LaczFormal.TM3.pts ((v + 1) + (2 - v))) =
      dist (Erdos634.Draft.LaczFormal.TM3.pts (v + (2 - v))) (Erdos634.Draft.LaczFormal.TM3.pts ((v + 2) + (2 - v)))
    rw [add_comm v (2 - v), k0, k1, k2]; exact hd
  have hcw : CommAngles (witTri v) := by
    intro i j
    obtain ⟨q, hq⟩ := hcomm (i + (2 - v)) (j + (2 - v))
    exact ⟨q, by unfold witTri; rw [aar, aar]; exact hq⟩
  have h4 : (witTri v).angleAt (v + 1) ≠ Real.pi / 4 := by rw [hang]; intro h; linarith
  have h3 : (witTri v).angleAt (v + 1) ≠ Real.pi / 3 := by rw [hang]; intro h; linarith
  exact ⟨hiso, hcw, h4, h3, thm53_cT_isosceles_any _ v hiso hcw h4 h3⟩

end Erdos634.Laczkovich9

#print axioms Erdos634.Laczkovich9.cSet_relabel
#print axioms Erdos634.Laczkovich9.thm53_cT_isosceles_any
#print axioms Erdos634.Laczkovich9.thm53_full_any
#print axioms Erdos634.Laczkovich9.witness_any
