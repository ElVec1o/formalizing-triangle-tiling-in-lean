import Erdos634.Draft.BeesonFan8Wall

/-!
# SpokeLabels 8, part 2: the order of a side fan with three tiles

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Lemma 31), Beeson, Laczkovich, Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

`side_fan_middle`: `F : ExtFan D V Unit` (a vertex on a side) with exactly three tiles; `x` starts right after the virtual sector (`Par (p x) (qe ())`) and `y` ends right
before it (`Par (pe ()) (q y)`), `x != y`.  Then the third tile `z` is between them: `Par (p z) (q x)` and `Par (p y) (q z)`
(cyclic order virtual | x | z | y | virtual).  This is the "Tile 1 and Tile 3 are the ends, Tile 4 is the middle" step.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem side_fan_middle {D : Dissection N} {V : Plane} (F : ExtFan D V Unit)
    (hcard : Fintype.card (AtV D V) = 3) (x y : AtV D V) (hxy : x ≠ y)
    (hx : Par (F.p x) (F.qe ())) (hy : Par (F.pe ()) (F.q y)) :
    ∃ z : AtV D V, z ≠ x ∧ z ≠ y ∧ (∀ w, w ≠ x → w ≠ y → w = z) ∧ Par (F.p z) (F.q x) ∧ Par (F.p y) (F.q z) := by
  classical
  have hc : Fintype.card (AtV D V ⊕ Unit) = 4 := by rw [Fintype.card_sum, hcard]; simp
  obtain ⟨n0, hn0, hn0e⟩ := F.hsurj (Sum.inr ())
  set g : ℕ → AtV D V ⊕ Unit := fun i => F.e (n0 + i) with hg
  have hmod : ∀ i, g i = F.e ((n0 + i) % 4) := by
    intro i
    have := e_mod F.e F.hper (by rw [hc]; norm_num) (n0 + i)
    rwa [hc] at this
  have hper : ∀ i, g (i + 4) = g i := by
    intro i; show F.e (n0 + (i + 4)) = F.e (n0 + i)
    rw [← add_assoc]; have := F.hper (n0 + i); rwa [hc] at this
  have hdist : ∀ i j, i < 4 → j < 4 → g i = g j → i = j := by
    intro i j hi hj h
    rw [hmod, hmod] at h
    have := F.hinj (by rw [hc]; simp; omega) (by rw [hc]; simp; omega) h
    omega
  have hP' : ∀ i, Par (Sum.elim F.p F.pe (g (i + 1))) (Sum.elim F.q F.qe (g i)) := by
    intro i; have := F.hP (n0 + i); simpa [hg, add_assoc] using this
  have g0 : g 0 = Sum.inr () := by simpa [hg] using hn0e
  have g4 : g 4 = Sum.inr () := by rw [hper 0, g0]
  -- g 1 = x
  have g1 : g 1 = Sum.inl x := by
    have h := hP' 0
    rw [g0] at h
    simp only [Sum.elim_inr] at h
    exact ext_first_ray_unique F _ _ (by simp only [Sum.elim_inl]; exact h.trans hx.symm)
  -- every g i, 1 ≤ i ≤ 3, is a tile
  have gt : ∀ i, 1 ≤ i → i ≤ 3 → ∃ t, g i = Sum.inl t := by
    intro i h1 h3
    rcases hgi : g i with t | u
    · exact ⟨t, rfl⟩
    · exfalso
      have : g i = g 0 := by rw [hgi, g0]
      have := hdist i 0 (by omega) (by omega) this
      omega
  obtain ⟨w, hw⟩ := gt 3 (by norm_num) (le_refl _)
  obtain ⟨z, hz⟩ := gt 2 (by norm_num) (by norm_num)
  -- g 3 = y
  have g3 : g 3 = Sum.inl y := by
    obtain ⟨j, -, hj⟩ := F.hsurj (Sum.inl y)
    have hPj := F.hP j
    rw [hj] at hPj
    simp only [Sum.elim_inl] at hPj
    have hnext : F.e (j + 1) = Sum.inr () :=
      ext_first_ray_unique F _ _ (by simp only [Sum.elim_inr]; exact hPj.trans hy.symm)
    have hw' := hP' 3
    rw [g4, hw] at hw'
    simp only [Sum.elim_inr, Sum.elim_inl] at hw'
    -- positions: e (j+1) = e n0
    have h1 : F.e ((j + 1) % 4) = F.e (n0 % 4) := by
      have a := e_mod F.e F.hper (by rw [hc]; norm_num) (j + 1)
      have b := e_mod F.e F.hper (by rw [hc]; norm_num) n0
      rw [hc] at a b; rw [← a, ← b, hnext, hn0e]
    have h2 := F.hinj (by rw [hc]; simp; omega) (by rw [hc]; simp; omega) h1
    have h3 : F.e j = F.e (n0 + 3) := by
      have a := e_mod F.e F.hper (by rw [hc]; norm_num) j
      have b := e_mod F.e F.hper (by rw [hc]; norm_num) (n0 + 3)
      rw [hc] at a b; rw [a, b]; congr 1; omega
    rw [hj] at h3
    show F.e (n0 + 3) = _
    exact h3.symm
  have hwy : w = y := Sum.inl_injective (hw.symm.trans g3)
  subst hwy
  have hzx : z ≠ x := by
    intro h; subst h
    have := hdist 2 1 (by norm_num) (by norm_num) (hz.trans g1.symm); omega
  have hzy : z ≠ w := by
    intro h; subst h
    have := hdist 2 3 (by norm_num) (by norm_num) (hz.trans g3.symm); omega
  refine ⟨z, hzx, hzy, ?_, ?_, ?_⟩
  · intro v hvx hvy
    -- card 3: x, w, z are all the tiles
    by_contra hvz
    have h4 : ({x, w, z, v} : Finset (AtV D V)).card = 4 := by
      simp [Finset.card_insert_of_notMem, hxy, hzx.symm, hvx.symm, hzy.symm, hvy.symm, Ne.symm hvz, Finset.card_pair (Ne.symm hvz)]
    have := Finset.card_le_univ ({x, w, z, v} : Finset (AtV D V))
    omega
  · have h := hP' 1
    rw [g1, hz] at h
    simpa using h
  · have h := hP' 2
    rw [hz, g3] at h
    simpa using h

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.side_fan_middle
