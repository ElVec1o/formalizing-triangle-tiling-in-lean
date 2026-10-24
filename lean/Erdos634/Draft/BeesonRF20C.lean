import Erdos634.Draft.BeesonRF20B

/-!
# Beeson 1206.2229 v4, Lemma 15 (propagation in `Gamma_a`): the link end `Q` carries a mismatch ray, and `link_next_a` (chunk C)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 15; model: 1206.1974 v7 `BeesonL84C.lemma71_real_w`, `BeesonL84E.link_next`), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `lemma15_real_w`: copy of `lemma71_real_w` with the half-fan step `lemma15_fan_v` (chunk B): for a `LinkUse` link `X Y` (`a` edges on Side 1, the extension tile not an `a` edge, `PivStrong`),
  `Y` is interior, there is a fan `F` at `Y` and adjacent tiles `y, z` with vertices at `Y` whose common ray has an `a`-length edge on exactly one side, and every ray in direction `F.q y` is left-maximal.
* `link_next_a`: with `NoRelation D` (no relation `j a = u b + v c`, `a = sideLen D 2`), `link_of_mismatch_print` turns this into `Y R` with `LinkCPrint D a Y R`: PROPAGATION, bullet 1 of printed Lemma 15
  (printed vertex types `(1,1,1)`, `(3,2,0)` appear as `type_count`; the cases of the printed proof are replaced by the parity argument of `lemma15_fan_v`).
Hypotheses are those of the printed Lemma 15: `3 alpha + 2 beta = pi` (`hrel`), `alpha/pi` irrational (`hirr`, the paper's standing assumption, printed Lemma 1), no `a`-relation (`hno`).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71 Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL82 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonL77
  Erdos634.Draft.BeesonL84 Erdos634.EdgeWordConversion

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

open scoped Classical in
theorem lemma15_real_w (D : CongruentDissection N) (kA : Fin 3)
    (hrel : 3 * mA D kA + 2 * mA D (kA + 1) = Real.pi ∨ 3 * mA D kA + 2 * mA D (kA + 2) = Real.pi)
    (hirr : ¬ ∃ q : ℚ, mA D kA = (q : ℝ) * Real.pi) {c : ℝ}
    (hc : c = dist (D.model.pts (kA + 1)) (D.model.pts (kA + 2))) {X Y : Plane} (hL : LinkUse D.toDissection c X Y) :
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
    exact lemma15_fan_v D F kA hrel hirr hc s t hs ht hvs hend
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




theorem link_next_a (D : CongruentDissection N) (kA : Fin 3)
    (hrel : 3 * mA D kA + 2 * mA D (kA + 1) = Real.pi ∨ 3 * mA D kA + 2 * mA D (kA + 2) = Real.pi)
    (hirr : ¬ ∃ q : ℚ, mA D kA = (q : ℝ) * Real.pi) {a : ℝ}
    (ha : a = dist (D.model.pts (kA + 1)) (D.model.pts (kA + 2))) (hcs : a = sideLen D 2) (hno : NoRelation D)
    {X Y : Plane} (hL : LinkUse D.toDissection a X Y) : ∃ R, LinkCPrint D.toDissection a Y R := by
  obtain ⟨hint, F, y, z, hpar, hx, hvy, hvz, hLM⟩ := lemma15_real_w D kA hrel hirr ha hL
  subst hcs
  exact link_of_mismatch_print D hno hint F y z hvy hvz hpar hx hLM

theorem link_next_a_print (D : CongruentDissection N) (kA : Fin 3)
    (hrel : 3 * mA D kA + 2 * mA D (kA + 1) = Real.pi ∨ 3 * mA D kA + 2 * mA D (kA + 2) = Real.pi)
    (hirr : ¬ ∃ q : ℚ, mA D kA = (q : ℝ) * Real.pi) {a : ℝ}
    (ha : a = dist (D.model.pts (kA + 1)) (D.model.pts (kA + 2))) (hcs : a = sideLen D 2) (hno : NoRelation D)
    {X Y : Plane} (hL : LinkCPrint D.toDissection a X Y) : ∃ R, LinkCPrint D.toDissection a Y R :=
  link_next_a D kA hrel hirr ha hcs hno (linkUse_of_linkCPrint hL)

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.lemma15_real_w
#print axioms Erdos634.Draft.BeesonRF20.link_next_a
#print axioms Erdos634.Draft.BeesonRF20.link_next_a_print
