import Mathlib
import Erdos634.Draft.BRPFW4Vertex

/-!
# BRPF W4, session S3: row orientation: the type of the tile across an a-edge, orientation of a row of far tiles

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Script port of `ThmDRowOrient.lean` (gamma = 2alpha tile) to the paper's tile (lattice `lpG`, frame `CtxBase`, fan layer `BRPFW4Fan`).
-/

open scoped Classical
open Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.TilePlacement Erdos634.Draft.SideRun Set
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1

variable {N : ℕ} {D : CongruentDissection N}

section row

variable {e f : ℕ} {α β γ L ax ay ε x : ℝ}

/-- **The type of the tile across an `a`-edge.** -/
theorem far_type (C : CtxBase D e f α β γ L ax ay ε x) {t : Fin N} {k m : Fin 3} (hkm : k ≠ m) {ξ η : ℝ}
    (hk : (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
    (hm : (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1))
    (hle : ∀ i, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts i) ≤ -lvG (e : ℝ) (f : ℝ) ε x (ξ + η + 1)) :
    ∃ b : Bool,
      (D.tile t).localAngle (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) = angValB α β (lowA b) ∧
      (D.tile t).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1)) = angValB α β (upA b) := by
  have S := C.S
  have hε := C.e2
  have hT := S.tile
  rcases m_edge_casesG S hε hkm hk hm hle with hD | hN
  · obtain ⟨h1, h2, -⟩ := D_anglesG S hε hD
    refine ⟨true, ?_, ?_⟩
    · rw [h1, S.hA.hγdef]; simp [lowA, angValB]
    · rw [h2]; simp [upA, angValB]
  · obtain ⟨h1, h2⟩ := N_anglesG S hε hN
    refine ⟨false, ?_, ?_⟩
    · rw [h1]; simp [lowA, angValB]
    · rw [h2, S.hA.hγdef]; simp [upA, angValB]

/-- **The type `D` carries its third vertex.** (Used to export the conclusion.) -/
theorem far_type_D (C : CtxBase D e f α β γ L ax ay ε x) {t : Fin N} {k m : Fin 3} (hkm : k ≠ m) {ξ η : ℝ}
    (hk : (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
    (hm : (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1))
    (hle : ∀ i, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts i) ≤ -lvG (e : ℝ) (f : ℝ) ε x (ξ + η + 1))
    (hang : (D.tile t).localAngle (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) = angValB α β Ang.ga) :
    HasV D t (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) (lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1))
      (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) (η + 1)) := by
  have S := C.S
  have hε := C.e2
  have hT := S.tile
  rcases m_edge_casesG S hε hkm hk hm hle with hD | hN
  · exact hD
  · exfalso
    obtain ⟨h1, -⟩ := N_anglesG S hε hN
    rw [h1] at hang
    -- β = γ is impossible: γ = 2α + β with α > 0
    have h5 : β = 2 * α + β := by
      have : β = angValB α β Ang.ga := hang
      simpa [angValB] using this
    have := S.hA.hα
    linarith

/-- Distinct far tiles at consecutive `a`-edges. -/
theorem far_ne_consec (C : CtxBase D e f α β γ L ax ay ε x) {ξ η : ℝ} {t t' : Fin N} {k m k' m' : Fin 3}
    (hkm : k ≠ m) (hk : (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
    (hm : (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1))
    (hkm' : k' ≠ m') (hk' : (D.tile t').pts k' = lpG (e : ℝ) (f : ℝ) ε x (ξ + 2) (η - 1))
    (hm' : (D.tile t').pts m' = lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) : t ≠ t' := by
  rintro rfl
  have S := C.S
  have hε := C.e2
  have hmk : m' = k := (D.tile t).indep.injective (hm'.trans hk.symm)
  subst hmk
  have hk'k : k' ≠ m' := hkm'
  have hmk' : m ≠ k' := by
    intro h
    rw [h] at hm
    have := lpG_eta_eq S.e0 S.hef' (hk'.symm.trans hm)
    linarith
  refine two_vertices_on_line (D.tile t) (GSG (e : ℝ) (f : ℝ) ε)
    (-lvG (e : ℝ) (f : ℝ) ε x (ξ + η + 1)) (GSG_ne S.e0 S.hef' hε) (fun i => ?_)
  rcases fin3_cover m' m k' hkm hk'k.symm hmk' i with h | h | h
  · rw [h, hk, GSG_lp hε]; congr 2; ring
  · rw [h, hm, GSG_lp hε]; congr 2; ring
  · rw [h, hk', GSG_lp hε]; congr 2; ring

/-- The near tile and the far tile at the same `a`-edge are different tiles. -/
theorem near_ne_far (C : CtxBase D e f α β γ L ax ay ε x) {ξ η : ℝ} {n t : Fin N}
    (hn : HasV D n (lpG (e : ℝ) (f : ℝ) ε x ξ η) (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)
      (lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1)))
    (hle : ∀ i, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts i) ≤ -lvG (e : ℝ) (f : ℝ) ε x (ξ + η + 1)) : n ≠ t := by
  rintro rfl
  have S := C.S
  have hε := C.e2
  obtain ⟨k, m, j, -, -, -, hk, -, -⟩ := hn
  have h1 := hle k
  rw [hk, GSG_lp hε] at h1
  have := lvG_lt (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (s := ξ + η) (s' := ξ + η + 1)
    S.e0 S.hef' (by linarith)
  linarith

/-- the row coordinate -/
def ηw (w i : ℕ) : ℝ := (w : ℝ) - 1 - i

/-- **Row orientation (R-mirror row step, no `N_push`).**
`w` near tiles `U(i, ηw w i)` (the towers of `H(w)`), `w` far tiles across their `a`-edges (all on the far side of the
diagonal `GSG = -lv w`), the interior diagonal vertices interior to the target, and the end `P = lp 0 w` a frontier non-vertex
of the target.  Then every far tile is the point-reflected tile `D_i`. -/
theorem row_orient_gen (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)))
    (hfar : ∀ i : ℕ, i < w → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) ∧
      ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ))
    (hint : ∀ i : ℕ, i + 1 < w → lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∈ interior D.target.carrier)
    (hPfan : 0 < w → ∀ (tW tE : Fin N), tW ≠ tE →
      (∃ k, (D.tile tW).pts k = lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1)) →
      (∃ k, (D.tile tE).pts k = lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1)) → ∀ a a' : Ang,
      (D.tile tW).localAngle (lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1)) = angValB α β a →
      (D.tile tE).localAngle (lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1)) = angValB α β a' →
      ∃ m : Cnt, FanB (Cnt.add (Cnt.add a.cnt a'.cnt) m)) :
    ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i + 1)) := by
  have S := C.S
  have hε := C.e2
  have hlevel : ∀ i : ℕ, (i : ℝ) + ηw w i + 1 = (w : ℝ) := by intro i; unfold ηw; ring
  -- total choices
  have hN0 : 0 < N := D.pos
  have hnear' : ∀ i : ℕ, ∃ t : Fin N, i < w → HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) := by
    intro i
    by_cases h : i < w
    · obtain ⟨t, ht⟩ := hnear i h; exact ⟨t, fun _ => ht⟩
    · exact ⟨⟨0, hN0⟩, fun h' => absurd h' h⟩
  have hfar' : ∀ i : ℕ, ∃ (t : Fin N) (k m : Fin 3), i < w → k ≠ m ∧
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) ∧
      ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) := by
    intro i
    by_cases h : i < w
    · obtain ⟨t, k, m, hx⟩ := hfar i h; exact ⟨t, k, m, fun _ => hx⟩
    · exact ⟨⟨0, hN0⟩, 0, 0, fun h' => absurd h' h⟩
  choose nF hnF using hnear'
  choose tF kF mF hF using hfar'
  have hle' : ∀ i : ℕ, i < w → ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile (tF i)).pts j)
      ≤ -lvG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + ηw w i + 1) := by
    intro i hi j
    rw [hlevel i]; exact (hF i hi).2.2.2 j
  -- the types
  have htype : ∀ i : ℕ, ∃ b : Bool, i < w →
      (D.tile (tF i)).localAngle (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) = angValB α β (lowA b) ∧
      (D.tile (tF i)).localAngle (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) = angValB α β (upA b) := by
    intro i
    by_cases h : i < w
    · obtain ⟨hkm, hk, hm, -⟩ := hF i h
      obtain ⟨b, hb⟩ := far_type C hkm hk hm (hle' i h)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨true, fun h' => absurd h' h⟩
  choose bF hbF using htype
  -- mid fans
  have hmid : ∀ i, i + 1 < w →
      ∃ m : Cnt, FanB (Cnt.add (Cnt.add (lowA (bF i)).cnt (upA (bF (i + 1))).cnt) m) := by
    intro i hi
    have hi' : i < w := by omega
    have ed1 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    have ed2 : ηw w (i + 1) = ηw w i - 1 := by unfold ηw; push_cast; ring
    -- near tiles
    have hn1 := hnF i hi'
    have hn2' := hnF (i + 1) hi
    have hn2 : HasV D (nF (i + 1)) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i - 1))
        (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 2) (ηw w i - 1)) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) :=
      hasV_congr hn2' (lpG_congr (by push_cast; ring) (by rw [ed2]))
        (lpG_congr (by push_cast; ring) (by rw [ed2]))
        (lpG_congr (by push_cast; ring) (by rw [ed2]; ring))
    have heq : ((i + 1 : ℕ) : ℝ) + ηw w (i + 1) + 1 = (i : ℝ) + ηw w i + 1 := by
      rw [ed2]; push_cast; ring
    refine vertexfan_G C (hint i hi) hn1 hn2 (tW := tF i) (tE := tF (i + 1))
      (hle' i hi') (fun j => by have := hle' (i + 1) hi j; rwa [heq] at this) ?_
      (lowA (bF i)) (upA (bF (i + 1))) ((hbF i hi').1) ?_
    · -- distinct far tiles
      obtain ⟨hkm, hk, hm, -⟩ := hF i hi'
      obtain ⟨hkm', hk', hm', -⟩ := hF (i + 1) hi
      refine far_ne_consec C hkm hk hm hkm' ?_ ?_
      · rw [hk']; exact lpG_congr (by push_cast; ring) (by rw [ed2])
      · rw [hm']; exact lpG_congr (by push_cast; ring) (by rw [ed2]; ring)
    · have := (hbF (i + 1) hi).2
      rw [← this]
      congr 1
      exact lpG_congr (by push_cast; ring) (by rw [ed2]; ring)
  -- end fan
  have hP : 0 < w → ∃ m : Cnt, FanB (Cnt.add (Cnt.add Ang.ga.cnt (upA (bF 0)).cnt) m) := by
    intro hw
    have hβpos : 0 < β := by
      have h := Erdos634.MarchFlank.cornerAngle_pos D.model 1
      have ed : cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = β := S.hM.hβ'
      rw [ed] at h; exact h
    have h3α : True := trivial
    have hnear0 := hnF 0 hw
    obtain ⟨hkm, hk, hm, -⟩ := hF 0 hw
    have hU := U_anglesG S hε hnear0
    have hvN : ∃ k, (D.tile (nF 0)).pts k = lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) := by
      obtain ⟨k, m, j, -, -, -, -, -, hj⟩ := hnear0
      exact ⟨j, hj⟩
    have hvF : ∃ k, (D.tile (tF 0)).pts k = lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) := by
      obtain ⟨hkm', hk', hm', -⟩ := hF 0 hw
      exact ⟨mF 0, hm'⟩
    refine hPfan hw (nF 0) (tF 0) ?_ hvN hvF
      Ang.ga (upA (bF 0)) ?_ ((hbF 0 hw).2)
    · refine near_ne_far C hnear0 ?_
      intro j
      have := hle' 0 hw j
      rwa [show ((0 : ℕ) : ℝ) + ηw w 0 + 1 = ((0 : ℕ) : ℝ) + ηw w 0 + 1 from rfl] at this
    · rw [hU.2.2, S.hA.hγdef]; simp [angValB]
  have hT := row_orient_combB w bF hmid hP
  intro i hi
  refine ⟨tF i, ?_⟩
  obtain ⟨hkm, hk, hm, -⟩ := hF i hi
  refine far_type_D C hkm hk hm (hle' i hi) ?_
  have := (hbF i hi).1
  rw [hT i hi] at this
  rw [this]; simp [lowA]

/-- the corner version: `P` a frontier non-vertex of the target -/
theorem row_orient (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)))
    (hfar : ∀ i : ℕ, i < w → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) ∧
      ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ))
    (hint : ∀ i : ℕ, i + 1 < w → lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∈ interior D.target.carrier)
    (hP0 : 0 < w → lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) ∈ frontier D.target.carrier ∧
      lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) ∉ Set.range D.target.pts) :
    ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i + 1)) := by
  have S := C.S
  have hβpos : 0 < β := by
    have h := Erdos634.MarchFlank.cornerAngle_pos D.model 1
    have ed : cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = β := S.hM.hβ'
    rw [ed] at h; exact h
  have h3α : True := trivial
  refine row_orient_gen C w hnear hfar hint (fun hw tW tE hne _ _ a a' hW hE => ?_)
  obtain ⟨hfr, hnv⟩ := hP0 hw
  exact pinfanB_ang D S.hA.hrel S.hA.hirr S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' (S.hM.hγ'.trans S.hA.hγdef) hfr hnv tW tE hne a a' hW hE

end row


end Erdos634.Draft.BRPFW4
