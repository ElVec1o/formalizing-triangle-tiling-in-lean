import Erdos634.Draft.BeesonL72L
import Erdos634.Draft.BeesonL72B

/-!
# Beeson 1206.1974 v7, Lemma 7.2: the in-degree of `Gamma_c` is at most 1 (for the `LinkC'` reading of Def. 6.1)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2: "the in-degree of each node of Gamma_c is at most 1"), Laczkovich (DCG 48 (2012)),
Beeson-Rosu, Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

`linkC'_in_degree`: two `LinkC'` links `PQ`, `P'Q` of a `CongruentDissection` ending at the same vertex `Q` start at the same vertex.  Uses the strengthened (iv)
(`LinkC'`, see the deviation table in PRINTED_ISSUES.md).  Proof: fan at `Q`; `T` = straight Side-2 sector of `PQ`; (a) `P'` on the ray `QP`: `left_max_unique`;
(b) `P'` on the opposite ray: the supported tile `Delta'` of `P'Q` (a `c` edge) shares a start/end ray with `T` or with the extension tile `E` of `PQ` (not a `c` edge):
`fan_same_start/end`; (c) `P'` off the line: the spokes `e'`, `-e'` of `Delta'`, `E'` lie in the closed half-plane opposite `T`, forcing `crs d e' = 0`.
No witness: `LinkC'` is not shown non-empty on a real tiling (PROGRESS_L71.md).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonL71

namespace Erdos634.Draft.BeesonL72

variable {N : ℕ}

theorem vertex_ne_T (D : Dissection N) {Q : Plane} (T x : AtV D Q) (hT : ∃ m, Q ∈ openSegment ℝ ((D.tile T.1).pts (m + 1)) ((D.tile T.1).pts (m + 2)))
    (hx : ∃ k, (D.tile x.1).pts k = Q) : x ≠ T := by
  intro heq
  obtain ⟨m, α, β, hα, hβ, hs, hq⟩ := hT
  obtain ⟨k, hk⟩ := hx
  rw [heq] at hk
  exact vertex_not_in_open_edge (D.tile T.1) (k := k) (a := m + 1) (b := m + 2)
    ((by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m) hα hβ hs (by rw [hk, hq])

theorem par_pos_le {a s e : V2} (h : Par s e) (hs : crs a s ≤ 0) : crs a e ≤ 0 := by
  obtain ⟨c, hc, h'⟩ := h.smul
  rw [h'] at hs
  have : crs a (c * e.1, c * e.2) = c * crs a e := by unfold crs; ring
  rw [this] at hs
  by_contra hh
  rw [not_le] at hh
  nlinarith

theorem par_neg_ge {a s e : V2} (h : Par s (-e.1, -e.2)) (hs : crs a s ≤ 0) : 0 ≤ crs a e := by
  obtain ⟨c, hc, h'⟩ := h.smul
  rw [h'] at hs
  have : crs a (c * (-e.1), c * (-e.2)) = -(c * crs a e) := by unfold crs; ring
  rw [this] at hs
  by_contra hh
  rw [not_le] at hh
  nlinarith

theorem crs_zero_of_par {a b e : V2} (h : Par a b) (h0 : crs a e = 0) : crs b e = 0 := by
  obtain ⟨c, hc, h'⟩ := h.smul
  rw [h'] at h0
  have : crs (c * b.1, c * b.2) e = c * crs b e := by unfold crs; ring
  rw [this] at h0
  exact (mul_eq_zero.mp h0).resolve_left hc.ne'

theorem linkC'_in_degree (D : CongruentDissection N) {c : ℝ} (hc0 : 0 ≤ c) {P P' Q : Plane}
    (hL : LinkC' D.toDissection c P Q) (hL' : LinkC' D.toDissection c P' Q) : P' = P := by
  have hint := link_interior (linkC'_linkC hL)
  have hvert : ∃ i k, (D.tile i).pts k = Q := hL.1.2.2.1
  obtain ⟨F⟩ := extFan_interior D.toDissection Q hvert hint
  have hPQ : P ≠ Q := hL.1.1
  have hP'Q : P' ≠ Q := hL'.1.1
  obtain ⟨σ, Δ, E, T, hvΔ, hvE, hTo, h1, h2⟩ := link_spokes D hc0 hL F
  obtain ⟨σ', Δ', E', T', hvΔ', hvE', hTo', h1', h2'⟩ := link_spokes D hc0 hL' F
  have hdis := tiles_disjoint D.toDissection Q F.p F.q F.hloc
  have hd0 : toV2 (P - Q) ≠ 0 := toV2_ne_zero (sub_ne_zero.mpr hPQ)
  have he0 : toV2 (P' - Q) ≠ 0 := toV2_ne_zero (sub_ne_zero.mpr hP'Q)
  by_cases hcol : crs (toV2 (P - Q)) (toV2 (P' - Q)) = 0
  · have hcol' : crs (toV2 (P' - Q)) (toV2 (P - Q)) = 0 := by unfold crs at hcol ⊢; linarith
    rcases par_or_neg he0 hd0 hcol' with hs | hs
    · -- same ray
      obtain ⟨t, ht, hte⟩ := hs.smul
      have hray : P' = Q + t • (P - Q) := by
        have e0 : P' 0 - Q 0 = t * (P 0 - Q 0) := congrArg Prod.fst hte
        have e1 : P' 1 - Q 1 = t * (P 1 - Q 1) := congrArg Prod.snd hte
        ext i; fin_cases i
        · simp; linarith
        · simp; linarith
      exact left_max_unique D.toDissection hL.1 hL'.1 hL.2.1 hL'.2.1 ht hray
    · -- opposite ray
      exfalso
      have hΔ'T := vertex_ne_T D.toDissection T Δ' hTo hvΔ'
      have hΔ'E : Δ' ≠ E → True := fun _ => trivial
      cases σ <;> cases σ'
      · -- σ = false, σ' = false : p Δ' || e' || nd, p T || nd
        obtain ⟨-, -, -, -, pT, -⟩ := h2 rfl
        obtain ⟨pΔ, -, -, -, -, -⟩ := h2' rfl
        exact fan_same_start D.toDissection F hΔ'T ((pΔ.trans hs).trans pT.symm)
      · -- σ = false, σ' = true : q Δ' || nd, q E || nd
        obtain ⟨-, -, qE, nE, -, -⟩ := h2 rfl
        obtain ⟨qΔ, nΔ, -, -, -, -⟩ := h1' rfl
        by_cases hEq : Δ' = E
        · subst hEq; exact nE nΔ
        · exact fan_same_end D.toDissection F hEq ((qΔ.trans hs).trans qE.symm)
      · -- σ = true, σ' = false : p Δ' || nd, p E || nd
        obtain ⟨-, -, pE, nE, -, -⟩ := h1 rfl
        obtain ⟨pΔ, nΔ, -, -, -, -⟩ := h2' rfl
        by_cases hEq : Δ' = E
        · subst hEq; exact nE nΔ
        · exact fan_same_start D.toDissection F hEq ((pΔ.trans hs).trans pE.symm)
      · -- σ = true, σ' = true : q Δ' || nd, q T || nd
        obtain ⟨-, -, -, -, -, qT⟩ := h1 rfl
        obtain ⟨qΔ, -, -, -, -, -⟩ := h1' rfl
        exact fan_same_end D.toDissection F hΔ'T ((qΔ.trans hs).trans qT.symm)
  · -- off the line
    exfalso
    have hΔ'T := vertex_ne_T D.toDissection T Δ' hTo hvΔ'
    have hE'T := vertex_ne_T D.toDissection T E' hTo hvE'
    -- T is a straight sector
    have hTs : Par (F.q T) (-(F.p T).1, -(F.p T).2) := by
      cases σ
      · obtain ⟨-, -, -, -, pT, qT⟩ := h2 rfl
        have := negPar pT
        have h3 : Par (-(F.p T).1, -(F.p T).2) (toV2 (P - Q)) := by simpa using this
        exact qT.trans h3.symm
      · obtain ⟨-, -, -, -, pT, qT⟩ := h1 rfl
        exact qT.trans (negPar pT).symm
    have hc1 := spoke_closed_half F.hok hdis hΔ'T hTs
    have hc2 := spoke_closed_half F.hok hdis hE'T hTs
    -- crs (p T) e' = 0
    have hz : crs (F.p T) (toV2 (P' - Q)) = 0 := by
      cases σ'
      · obtain ⟨pΔ, -, -, -, -, -⟩ := h2' rfl
        obtain ⟨-, -, qE, -, -, -⟩ := h2' rfl
        exact le_antisymm (par_pos_le pΔ hc1.1) (par_neg_ge qE hc2.2)
      · obtain ⟨qΔ, -, -, -, -, -⟩ := h1' rfl
        obtain ⟨-, -, pE, -, -, -⟩ := h1' rfl
        exact le_antisymm (par_pos_le qΔ hc1.2) (par_neg_ge pE hc2.1)
    -- p T || +-d  =>  crs d e' = 0
    apply hcol
    cases σ
    · obtain ⟨-, -, -, -, pT, -⟩ := h2 rfl
      have : crs (toV2 (P - Q)) (toV2 (P' - Q)) = 0 := by
        obtain ⟨c0, hc0', hp⟩ := pT.smul
        rw [hp] at hz
        have : crs (c0 * (-(toV2 (P - Q)).1), c0 * (-(toV2 (P - Q)).2)) (toV2 (P' - Q)) = -(c0 * crs (toV2 (P - Q)) (toV2 (P' - Q))) := by
          unfold crs; ring
        rw [this] at hz
        nlinarith
      exact this
    · obtain ⟨-, -, -, -, pT, -⟩ := h1 rfl
      exact crs_zero_of_par pT hz

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.linkC'_in_degree
