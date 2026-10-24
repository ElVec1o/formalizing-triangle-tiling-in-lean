import Erdos634.Draft.BeesonL84B
import Erdos634.Draft.BeesonL84D

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEPS R1 + R2 + R3: `lemma71_real_w`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1, Lemma 7.2 proof), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`LinkUse`: the part of a link that `lemma71_real` actually reads: `InternalSeg`, clause (i) (a Side-1 supported tile with a vertex at `Y`; all Side-1 supported edges are `c` edges), clause (iii),
plus `PivStrong` (used only for `hLM`).  Both `LinkC'` and `LinkCPrint` give it (`linkUse_of_linkCPrint`, `linkUse_of_linkC'`).  Finding: clauses (ii), (iv), `LeftMax` and the (i)-first-part
(tile at `X`) of the link are NOT used by `lemma71_real`.

`lemma71_real_w` (copy of `lemma71_real_all`, new hypothesis `LinkUse`): exports (R3) `Y` interior to the target, (R1) `y`, `z` have a vertex at `Y`, and (R2) `hLM`: every ray `Y + x d`, `toV2 d = F.q y`,
is left-maximal (the fan lies on the Side-1 half plane, so `-d` enters the interior of the pivot tile of `PivStrong`: `fan_crs_pos`, `crs_scale_left`, `back_into_tile`, `leftMax_of_back`).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71 Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL82 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonL77

namespace Erdos634.Draft.BeesonL84

variable {N : ℕ}

def LinkUse (D : Dissection N) (c : ℝ) (X Y : Plane) : Prop :=
  InternalSeg D X Y ∧ ∃ σ : Bool,
    (∃ i m, Supp D X Y i m ∧ OnSide D σ X Y i m ∧ ((D.tile i).pts (m + 1) = Y ∨ (D.tile i).pts (m + 2) = Y)) ∧
    (∀ i m, Supp D X Y i m → OnSide D σ X Y i m → CEdge D c i m) ∧
    (∃ i m, OnSide D σ X Y i m ∧ ¬ CEdge D c i m ∧
      (((D.tile i).pts (m + 1) = Y ∧ ∃ t : ℝ, 0 < t ∧ (D.tile i).pts (m + 2) = Y + t • (Y - X)) ∨
       ((D.tile i).pts (m + 2) = Y ∧ ∃ t : ℝ, 0 < t ∧ (D.tile i).pts (m + 1) = Y + t • (Y - X)))) ∧
    PivStrong D σ X Y

theorem linkUse_of_linkCPrint {D : Dissection N} {c : ℝ} {X Y : Plane} (h : LinkCPrint D c X Y) : LinkUse D c X Y := by
  obtain ⟨h1, -, σ, -, a2, a3, -, -, e3, -, piv⟩ := h
  exact ⟨h1, σ, a2, a3, e3, piv⟩

theorem linkUse_of_linkC' {D : Dissection N} {c : ℝ} {X Y : Plane} (h : LinkC' D c X Y) : LinkUse D c X Y := by
  obtain ⟨h1, -, σ, -, a2, a3, -, -, e3, -, piv⟩ := h
  exact ⟨h1, σ, a2, a3, e3, piv⟩

theorem fin3_p11 (m : Fin 3) : m + 1 + 1 = m + 2 := by fin_cases m <;> rfl
theorem fin3_p12 (m : Fin 3) : m + 1 + 2 = m := by fin_cases m <;> rfl

/-- `hLM` from a pivot tile: the edge `m` of tile `i` lies on the line `XY` with `Y` in its open interior, the third vertex is on the side where
`sg * cross (Y-X) (. - X)` is positive, and `d` points to the other side (`sg * cross (Y-X) d < 0`). -/
theorem hLM_of_pivot (D : Dissection N) {X Y d : Plane} (hd0 : d ≠ 0) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (i : Fin N) (m : Fin 3)
    (hc1 : crX X Y ((D.tile i).pts (m + 1)) = 0) (hc2 : crX X Y ((D.tile i).pts (m + 2)) = 0)
    (hYs : Y ∈ openSegment ℝ ((D.tile i).pts (m + 1)) ((D.tile i).pts (m + 2)))
    (hC : 0 < sg * cross (Y - X) ((D.tile i).pts m - X)) (hdw : sg * cross (Y - X) d < 0) :
    ∀ x : ℝ, 0 < x → LeftMax D Y (Y + x • d) := by
  have c1 : cross (Y - X) ((D.tile i).pts (m + 1) - X) = 0 := by simpa [crX, crs_toV2] using hc1
  have c2 : cross (Y - X) ((D.tile i).pts (m + 2) - X) = 0 := by simpa [crX, crs_toV2] using hc2
  have hsub : ∀ a : Plane, cross (sg • (Y - X)) (a - Y) = sg * cross (Y - X) (a - X) := by
    intro a
    rw [cross_smul_left]
    congr 1
    simp only [cross, PiLp.sub_apply]; ring
  refine leftMax_of_back D hd0 ?_
  have h := back_into_tile (D.tile i) (m + 1) (sg • (Y - X)) d Y
    (by rw [hsub, c1]; ring) (by rw [fin3_p11, hsub, c2]; ring)
    (by rw [fin3_p12, hsub]; exact hC) (by rw [fin3_p11]; exact hYs) (by rw [cross_smul_left]; exact hdw)
  intro ε hε
  obtain ⟨s, hs0, hsε, hint⟩ := h ε hε
  exact ⟨s, hs0, hsε, i, hint⟩


open scoped Classical in
theorem lemma71_real_w (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) {X Y : Plane} (hL : LinkUse D.toDissection c X Y) :
    Y ∈ interior D.target.carrier ∧
    ∃ F : ExtFan D.toDissection Y Empty, ∃ y z : AtV D.toDissection Y, Par (F.p z) (F.q y) ∧
      ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) ∧
      (∃ k, (D.tile y.1).pts k = Y) ∧ (∃ k, (D.tile z.1).pts k = Y) ∧
      (∀ d : Plane, toV2 d = F.q y → ∀ x : ℝ, 0 < x → LeftMax D.toDissection Y (Y + x • d)) := by
  obtain ⟨⟨hXY, -, -, -, hopen⟩, σ, ⟨iΔ, mΔ, hSΔ, hOΔ, hendΔ⟩, hall, ⟨iE, mE, hOE, hnotc, hex⟩, hpiv⟩ := hL
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  -- Y is a vertex, and an interior point of the target
  have hvertE : ∃ k, (D.tile iE).pts k = Y := by
    rcases hex with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hvertΔ : ∃ k, (D.tile iΔ).pts k = Y := by
    rcases hendΔ with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hintY : Y ∈ interior D.target.carrier := by
    rcases hex with ⟨-, t, ht, hW⟩ | ⟨-, t, ht, hW⟩
    · refine interior_of_link hXY hopen ht (W := (D.tile iE).pts (mE + 2)) hW ?_
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨iE, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
    · refine interior_of_link hXY hopen ht (W := (D.tile iE).pts (mE + 1)) hW ?_
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨iE, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
  have hvert : ∃ i k, (D.tile i).pts k = Y := by
    obtain ⟨k, hk⟩ := hvertΔ; exact ⟨iΔ, k, hk⟩
  obtain ⟨F⟩ := extFan_interior D.toDissection Y hvert hintY
  have memE : Y ∈ (D.tile iE).carrier := by
    obtain ⟨k, hk⟩ := hvertE; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  have memΔ : Y ∈ (D.tile iΔ).carrier := by
    obtain ⟨k, hk⟩ := hvertΔ; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  set sE : AtV D.toDissection Y := ⟨iE, memE⟩ with hsE
  set sΔ : AtV D.toDissection Y := ⟨iΔ, memΔ⟩ with hsΔ
  have hXY' : X ≠ Y := hXY
  -- c-ness of the two end edges
  have hcΔ : dist ((D.tile iΔ).pts (mΔ + 1)) ((D.tile iΔ).pts (mΔ + 2)) = c := hall iΔ mΔ hSΔ hOΔ
  have hncE : dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) ≠ c := hnotc
  have hsqne : dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) ^ 2 ≠ c ^ 2 := by
    have hd0 : 0 ≤ dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) := dist_nonneg
    generalize dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) = d at hncE hd0 ⊢
    intro h
    rcases lt_or_gt_of_ne hncE with h' | h' <;> nlinarith
  have hsΔend := supp_end D.toDissection F sΔ hXY' mΔ hSΔ hendΔ hvertΔ σ hOΔ
  have hsEend := ext_end D.toDissection F sE hXY' mE hvertE σ hOE hex
  have fanv : ∀ (s t : AtV D.toDissection Y) (u : V2), Par (F.p s) u → Par (F.q t) (-u.1, -u.2) →
      (∃ k, (D.tile s.1).pts k = Y) →
      ((nsq (F.p s) ≠ c ^ 2 ∧ nsq (F.q t) = c ^ 2) ∨ (nsq (F.p s) = c ^ 2 ∧ nsq (F.q t) ≠ c ^ 2)) →
      ∃ a r j : ℕ, j < r ∧ ∃ y z : AtV D.toDissection Y, F.e (a + j) = Sum.inl y ∧ F.e (a + j + 1) = Sum.inl z ∧
        ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) ∧
        (∃ k, (D.tile y.1).pts k = Y) ∧ (∃ k, (D.tile z.1).pts k = Y) ∧ 0 < crs (F.p s) (F.q y) := by
    intro s t u hs ht hvs hend
    by_cases h : mA D (kR + 1) = mA D (kR + 2)
    · exact lemma71_fan_iso_v D F kR hR h hc s t hs ht hvs hend
    · exact lemma71_fan_v D F kR hR h hH hc s t hs ht hvs hend
  have hnegXY : (-(toV2 (Y - X)).1, -(toV2 (Y - X)).2) = toV2 (X - Y) := by simp [toV2]
  have hnegYX : (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2) = toV2 (Y - X) := by simp [toV2]
  cases σ
  · -- Side false: s = tile on XY (p-spoke along X - Y), t = extension tile (q-spoke along Y - X)
    obtain ⟨hP, hnP⟩ := hsΔend.2 rfl
    obtain ⟨hQ, hnQ⟩ := hsEend.2 rfl
    have key := fanv sΔ sE (toV2 (X - Y)) hP (by rw [hnegYX]; exact hQ) hvertΔ
      (Or.inr ⟨by rw [hnP, hcΔ], by rw [hnQ]; exact hsqne⟩)
    obtain ⟨a, r, j, hj, y, z, hy, hz, hres, hvy, hvz, hcr⟩ := key
    refine ⟨hintY, F, y, z, ?_, hres, hvy, hvz, ?_⟩
    · have := F.hP (a + j)
      rw [hy, hz] at this
      exact this
    · have hu := crs_scale_left hP hcr
      intro d hd
      have hcd : 0 < cross (X - Y) d := by rw [← crs_toV2, hd]; exact hu
      have hd0 : d ≠ 0 := by rintro rfl; simp [cross] at hcd
      obtain ⟨ip, mp, hOp, hp1, hp2, hpY⟩ := hpiv
      have hOp' : 0 < crX X Y ((D.tile ip).pts mp) := by simpa [OnSide] using hOp
      have hn : cross (Y - X) d = - cross (X - Y) d := by simp [cross]; ring
      exact hLM_of_pivot D.toDissection hd0 1 (Or.inl rfl) ip mp hp1 hp2 hpY
        (by rw [one_mul]; simpa [crX, crs_toV2] using hOp') (by rw [one_mul, hn]; linarith)
  · obtain ⟨hP, hnP⟩ := hsEend.1 rfl
    obtain ⟨hQ, hnQ⟩ := hsΔend.1 rfl
    have key := fanv sE sΔ (toV2 (Y - X)) hP (by rw [hnegXY]; exact hQ) hvertE
      (Or.inl ⟨by rw [hnP]; exact hsqne, by rw [hnQ, hcΔ]⟩)
    obtain ⟨a, r, j, hj, y, z, hy, hz, hres, hvy, hvz, hcr⟩ := key
    refine ⟨hintY, F, y, z, ?_, hres, hvy, hvz, ?_⟩
    · have := F.hP (a + j)
      rw [hy, hz] at this
      exact this
    · have hu := crs_scale_left hP hcr
      intro d hd
      have hcd : 0 < cross (Y - X) d := by rw [← crs_toV2, hd]; exact hu
      have hd0 : d ≠ 0 := by rintro rfl; simp [cross] at hcd
      obtain ⟨ip, mp, hOp, hp1, hp2, hpY⟩ := hpiv
      have hOp' : crX X Y ((D.tile ip).pts mp) < 0 := by simpa [OnSide] using hOp
      exact hLM_of_pivot D.toDissection hd0 (-1) (Or.inr rfl) ip mp hp1 hp2 hpY
        (by simpa [crX, crs_toV2] using hOp') (by linarith)



end Erdos634.Draft.BeesonL84

#print axioms Erdos634.Draft.BeesonL84.lemma71_real_w

#print axioms Erdos634.Draft.BeesonL84.lemma71_real_w
#print axioms Erdos634.Draft.BeesonL84.hLM_of_pivot
