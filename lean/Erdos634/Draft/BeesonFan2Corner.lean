import Erdos634.Draft.BeesonFanVertex
import Erdos634.Draft.LaczFormalGraphWit

/-!
# VertexFan 2, part 1: the fan at a CORNER of the target

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 4), Beeson (arXiv 1206.2229 Lemma 12), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

`corner_fan_spokes`: at a vertex of the tiling that is a corner `D.target.pts j` of the target, the tiles at `V` form a linear fan
between the two target sides `pT`, `qT`; the corner angle `wd pT qT` is the sum of the tile angles; the number of distinct edge rays
(spokes) is the number of tiles plus one (Beeson Lemma 12: edges = tiles + 1 at a corner); both target sides are spokes.
Proof: `vertex_fan_corner` (two virtual sectors `(qT,-qT)`, `(-qT,pT)`), `cyc_spokes_card` on the `k+2` sectors, and the removal of the one
ray `-qT` that is not a ray of any tile.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonFan

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

variable {N : ℕ}

theorem corner_fan_spokes (D : Dissection N) (j : Fin 3) (hvert : ∃ i k, (D.tile i).pts k = D.target.pts j) :
    ∃ (pT qT : V2) (p q : AtV D (D.target.pts j) → V2),
      SecOK pT qT ∧ 0 < crs pT qT ∧ wd pT qT = D.target.localAngle (D.target.pts j) ∧
      (∀ s, SecOK (p s) (q s)) ∧ (∀ s, LocalCone (D.tile s.1) (D.target.pts j) (p s) (q s)) ∧
      (∀ s, wd (p s) (q s) = (D.tile s.1).localAngle (D.target.pts j)) ∧
      (spokes p q).card = Fintype.card (AtV D (D.target.pts j)) + 1 ∧
      dirOf pT ∈ spokes p q ∧ dirOf qT ∈ spokes p q ∧
      ∑ s, wd (p s) (q s) = wd pT qT := by
  classical
  set V := D.target.pts j with hVdef
  obtain ⟨pT, qT, p, q, e, hokT, hcrs, hlocT, hwdT, -, hok, hloc, hwd, -, hpar, hper, hinj, hsurj⟩ :=
    vertex_fan_corner D j hvert
  have hqT : qT ≠ 0 := hokT.ne_q
  have hpT : pT ≠ 0 := hokT.ne_p
  set pe : Bool → V2 := fun b => if b then (-qT.1, -qT.2) else qT with hpe
  set qe : Bool → V2 := fun b => if b then pT else (-qT.1, -qT.2) with hqe
  have hok1 : SecOK qT (-qT.1, -qT.2) := Or.inr ⟨crs_straight qT, dt_straight_neg hqT⟩
  have hok2 : SecOK (-qT.1, -qT.2) pT := by
    left
    have : crs (-qT.1, -qT.2) pT = crs pT qT := by unfold crs; ring
    rw [this]; exact hcrs
  have hokE : AllOK (Sum.elim p pe) (Sum.elim q qe) := by
    intro o
    rcases o with s | b
    · exact hok s
    · cases b <;> simp [hpe, hqe, hok1, hok2]
  have hneg : ((-qT.1, -qT.2) : V2) ≠ 0 := by
    intro h
    apply hqT
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    exact Prod.ext (by simpa using a) (by simpa using b)
  -- virtual interiors lie outside the target cone
  have hnc : ∀ (b : Bool) (z : V2), inInt (pe b) (qe b) z → ¬ inCone pT qT z := by
    intro b z hz hin
    cases b <;> simp only [hpe, hqe, Bool.false_eq_true, if_true, if_false] at hz
    · obtain ⟨a1, a2⟩ := hz; obtain ⟨b1, b2⟩ := hin
      unfold crs at a1 a2 b1 b2; nlinarith
    · obtain ⟨a1, a2⟩ := hz; obtain ⟨b1, b2⟩ := hin
      unfold crs at a1 a2 b1 b2; nlinarith
  obtain ⟨R, hR, hRT⟩ := hlocT
  have htv : ∀ (t : AtV D V) (b : Bool) (z : V2), inInt (pe b) (qe b) z → inInt (p t) (q t) z → False := by
    intro t b z hz1 hz2
    obtain ⟨rt, hrt, ht⟩ := hloc t
    obtain ⟨ε, hε, hd⟩ := exists_ptOf_small V z (lt_min hrt hR)
    have hds : dist (ptOf V z ε) V < rt := lt_of_lt_of_le hd (min_le_left _ _)
    have hdR : dist (ptOf V z ε) V < R := lt_of_lt_of_le hd (min_le_right _ _)
    have hz2' := hz2
    rw [← inInt_smul_iff hε, ← toV2_ptOf V z ε] at hz2'
    have h1 := mem_interior_of_inInt ht hds hz2'
    have h2 : ptOf V z ε ∈ D.target.carrier := by
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨t.1, interior_subset h1⟩
    have h3 := (hRT _ hdR).mp h2
    rw [toV2_ptOf, inCone_smul_iff hε] at h3
    exact hnc b z hz1 h3
  have hdis : Disjoint' (Sum.elim p pe) (Sum.elim q qe) := by
    intro o1 o2 hne z ⟨hz1, hz2⟩
    rcases o1 with s | b <;> rcases o2 with t | b'
    · exact tiles_disjoint D V p q hloc s t (fun h => hne (by rw [h])) z ⟨hz1, hz2⟩
    · exact htv s b' z hz2 hz1
    · exact htv t b z hz1 hz2
    · have hbb : b ≠ b' := fun h => hne (by rw [h])
      cases b <;> cases b' <;> simp only [Sum.elim_inr, hpe, hqe, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false] at hz1 hz2
      · exact hbb rfl
      · obtain ⟨a1, a2⟩ := hz1
        obtain ⟨b1, b2⟩ := hz2
        unfold crs at a1 a2 b1 b2; nlinarith
      · obtain ⟨a1, a2⟩ := hz1
        obtain ⟨b1, b2⟩ := hz2
        unfold crs at a1 a2 b1 b2; nlinarith
      · exact hbb rfl
  haveI : Nonempty (AtV D V ⊕ Bool) := ⟨Sum.inr true⟩
  obtain ⟨hcard, hsp⟩ := cyc_spokes_card e hokE hdis hpar hper hinj hsurj
  have hk : 0 < Fintype.card (AtV D V ⊕ Bool) := Fintype.card_pos
  set d : V2 := dirOf (-qT.1, -qT.2) with hd
  have hdA : d ∈ spokes (Sum.elim p pe) (Sum.elim q qe) := by
    rw [hsp]; exact Finset.mem_image.mpr ⟨Sum.inr true, Finset.mem_univ _, rfl⟩
  -- the ray of qT belongs to the tile spokes
  have hqS : dirOf qT ∈ spokes p q := by
    obtain ⟨n0, -, hn0⟩ := hsurj (Sum.inr false)
    have h1 := hpar (n0 + Fintype.card (AtV D V ⊕ Bool) - 1)
    rw [e_pred e hper hk n0, hn0] at h1
    rcases hm : e (n0 + Fintype.card (AtV D V ⊕ Bool) - 1) with s | b
    · rw [hm] at h1
      simp only [Sum.elim_inl, Sum.elim_inr, hpe, hqe, Bool.false_eq_true, if_false] at h1
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, (dirOf_eq_of_par h1.symm)⟩)
    · rw [hm] at h1
      exfalso
      cases b <;> simp only [Sum.elim_inr, hpe, hqe, Bool.false_eq_true, if_true, if_false] at h1
      · have := h1.2
        have h3 : dt qT (-qT.1, -qT.2) = -(nsq qT) := by unfold dt nsq; ring
        rw [h3] at this
        have := nsq_pos hqT
        linarith
      · have := h1.1
        have h3 : crs qT pT = -crs pT qT := by unfold crs; ring
        rw [h3] at this
        linarith
  have hpS : dirOf pT ∈ spokes p q := by
    obtain ⟨n0, -, hn0⟩ := hsurj (Sum.inr true)
    have h1 := hpar n0
    rw [hn0] at h1
    simp only [Sum.elim_inr, hpe, hqe, if_true] at h1
    rcases hm : e (n0 + 1) with s | b
    · rw [hm] at h1
      simp only [Sum.elim_inl] at h1
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, (dirOf_eq_of_par h1)⟩)
    · rw [hm] at h1
      exfalso
      cases b <;> simp only [Sum.elim_inr, hpe, hqe, Bool.false_eq_true, if_true, if_false] at h1
      · have := h1.1
        have h3 : crs qT pT = -crs pT qT := by unfold crs; ring
        rw [h3] at this
        linarith
      · have := h1.1
        have h3 : crs (-qT.1, -qT.2) pT = crs pT qT := by unfold crs; ring
        rw [h3] at this
        linarith
  have hEq : spokes p q = (spokes (Sum.elim p pe) (Sum.elim q qe)).erase d := by
    ext x
    rw [Finset.mem_erase]
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨?_, ?_⟩
        · intro h
          have := p_par_inj e hokE hdis hpar hper hinj hsurj hk (a := Sum.inl s) (b := Sum.inr true)
            (par_of_dirOf_eq (hok s).ne_p hneg h)
          exact Sum.inl_ne_inr this
        · rw [hsp]; exact Finset.mem_image.mpr ⟨Sum.inl s, Finset.mem_univ _, rfl⟩
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨m, -, hm⟩ := hsurj (Sum.inl s)
        have h1 := hpar m
        rw [hm] at h1
        simp only [Sum.elim_inl] at h1
        refine ⟨?_, ?_⟩
        · intro h
          have hp : Par (q s) (-qT.1, -qT.2) :=
            par_of_dirOf_eq (hok s).ne_q hneg h
          exact (end_inj _ _ hokE hdis (s := Sum.inl s) (s' := Sum.inr false) (by simp))
            (by simpa [hqe] using hp.symm)
        · rw [hsp]
          exact Finset.mem_image.mpr ⟨e (m + 1), Finset.mem_univ _, (dirOf_eq_of_par h1)⟩
    · rintro ⟨hne, hx⟩
      rw [hsp] at hx
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.mp hx
      rcases o with s | b
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
      · cases b
        · simpa [hpe] using hqS
        · exact absurd rfl hne
  refine ⟨pT, qT, p, q, hokT, hcrs, hwdT, hok, hloc, hwd, ?_, hpS, hqS, ?_⟩
  · rw [hEq, Finset.card_erase_of_mem hdA, hcard, Fintype.card_sum, Fintype.card_bool]
    rfl
  · rw [tiles_angle_sum D V p q hwd, D.sum_localAngle_eq V, ← hwdT]

/-- Non-vacuity: the corner `0` of the centroid 3-split is a tiling vertex; spokes = tiles + 1 there. -/
theorem corner_fan_witness :
    ∃ (D : Dissection 3) (pT qT : V2) (p q : AtV D (D.target.pts 0) → V2),
      (spokes p q).card = Fintype.card (AtV D (D.target.pts 0)) + 1 ∧ ∑ s, wd (p s) (q s) = wd pT qT := by
  obtain ⟨D, V, -, -, hc⟩ := centroid_dissection_witness
  obtain ⟨pT, qT, p, q, -, -, -, -, -, -, hcard, -, -, hsum⟩ := corner_fan_spokes D 0 hc
  exact ⟨D, pT, qT, p, q, hcard, hsum⟩

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.corner_fan_spokes
#print axioms Erdos634.Draft.BeesonFan.corner_fan_witness
