import Erdos634.Draft.BeesonL71L
import Erdos634.Draft.BeesonL71G
import Erdos634.Draft.BeesonL71A

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk M: the fan-level statement of Lemma 7.1

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`lemma71_fan`: interior fan `F` at `V`, right-tile model (`kR`, `c` hypotenuse, `alpha <> beta`: EXTRA hypothesis, see PRINTED_ISSUES.md; the case `alpha = beta` is covered by `BeesonL71O.lemma71_fan_iso`) with the printed
hypothesis `L71Hyp alpha beta`; two tiles `s`, `t` whose spokes `F.p s`, `F.q t` are opposite (positively parallel to `u`, `-u`), `s` a vertex tile at `V`,
and exactly one of the two end spokes carries a `c` edge.  Then two consecutive tiles `y`, `z` of the half-fan between them have, on their common ray,
a `c` edge on exactly one side: the printed "a/c or b/c edge at `Q`".
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71

namespace Erdos634.Draft.BeesonL71

variable {N : ℕ}

theorem mA_lt_pi (D : CongruentDissection N) (g : Fin 3) : mA D g < Real.pi := by
  have h := mA_rot D g
  have p1 := mA_pos D (g + 1)
  have p2 := mA_pos D (g + 2)
  linarith

theorem tile_class (D : CongruentDissection N) (i : Fin N) (V : Plane) (h0 : 0 < (D.tile i).localAngle V)
    (h1 : (D.tile i).localAngle V < Real.pi) :
    (∃ k, (D.tile i).pts k = V) ∧ ∃ g, (D.tile i).localAngle V = mA D g := by
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) V with ⟨j, hj, -⟩ | h | h | h
  · obtain ⟨σ, hσ, -⟩ := Erdos634.Draft.BeesonFan.tile_sigma D i
    refine ⟨⟨j, hj.symm⟩, σ.symm j, ?_⟩
    have := hσ (σ.symm j)
    rw [Equiv.apply_symm_apply] at this
    rw [hj]; exact this
  · exfalso; linarith [Real.pi_pos]
  · exfalso; linarith
  · exfalso; linarith

theorem vertex_angle_lt (D : CongruentDissection N) (i : Fin N) (k : Fin 3) :
    (D.tile i).localAngle ((D.tile i).pts k) < Real.pi := by
  obtain ⟨σ, hσ, -⟩ := Erdos634.Draft.BeesonFan.tile_sigma D i
  have := hσ (σ.symm k)
  rw [Equiv.apply_symm_apply] at this
  rw [this]; exact mA_lt_pi D _

open scoped Classical in
theorem lemma71_fan (D : CongruentDissection N) {V : Plane} (F : ExtFan D.toDissection V Empty) (kR : Fin 3)
    (hR : mA D kR = Real.pi / 2) (hαβ : mA D (kR + 1) ≠ mA D (kR + 2))
    (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2)))
    (s t : AtV D.toDissection V) {u : V2} (hs : Par (F.p s) u) (ht : Par (F.q t) (-u.1, -u.2))
    (hvs : ∃ k, (D.tile s.1).pts k = V)
    (hend : (nsq (F.p s) ≠ c ^ 2 ∧ nsq (F.q t) = c ^ 2) ∨ (nsq (F.p s) = c ^ 2 ∧ nsq (F.q t) ≠ c ^ 2)) :
    ∃ a r j : ℕ, j < r ∧ ∃ y z : AtV D.toDissection V, F.e (a + j) = Sum.inl y ∧ F.e (a + j + 1) = Sum.inl z ∧
      ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) := by
  obtain ⟨a, r, hea, her, hrC, hsum⟩ := half_fan D.toDissection F s t hs ht
  -- the tile at position a + i
  have hxs : ∀ i, ∃ y : AtV D.toDissection V, F.e (a + i) = Sum.inl y := by
    intro i
    rcases h : F.e (a + i) with y | e
    · exact ⟨y, rfl⟩
    · exact e.elim
  choose xs hxs using hxs
  have hxs0 : xs 0 = s := by
    have := hxs 0
    rw [add_zero, hea] at this
    exact (Sum.inl.inj this).symm
  have hxsr : xs r = t := by
    have := hxs r
    rw [her] at this
    exact (Sum.inl.inj this).symm
  have hw : ∀ i, fanW F (a + i) = (D.tile (xs i).1).localAngle V := by
    intro i
    unfold fanW fanP fanQ
    rw [hxs i]
    exact F.hwd (xs i)
  have hwpos : ∀ i, 0 < fanW F (a + i) := fun i => fanW_pos F _
  have hwle : ∀ i, fanW F (a + i) ≤ Real.pi := fun i => wd_le_pi _ _
  -- r >= 1 and every angle < pi
  obtain ⟨k0, hk0⟩ := hvs
  have hs_lt : (D.tile s.1).localAngle V < Real.pi := by
    have := vertex_angle_lt D s.1 k0
    rwa [hk0] at this
  have hr1 : 1 ≤ r := by
    by_contra h
    have h0 : r = 0 := by omega
    subst h0
    have h0' : fanW F (a + 0) = Real.pi := by simpa using hsum
    rw [hw 0, hxs0] at h0'
    linarith
  have hlt : ∀ i, i ≤ r → fanW F (a + i) < Real.pi := by
    intro i hi
    obtain ⟨j, hj, hji⟩ : ∃ j, j ≤ r ∧ j ≠ i := by
      by_cases h : i = 0
      · exact ⟨1, hr1, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have hsub : ({i, j} : Finset ℕ) ⊆ Finset.range (r + 1) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp <;> omega
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => fanW F (a + m)) hsub (fun m _ _ => (hwpos m).le)
    rw [Finset.sum_pair (Ne.symm hji), hsum] at this
    linarith [hwpos j]
  -- classification of the tiles
  have hcls : ∀ i, ∃ g : Fin 3, i ≤ r → (∃ k, (D.tile (xs i).1).pts k = V) ∧ (D.tile (xs i).1).localAngle V = mA D g := by
    intro i
    by_cases hi : i ≤ r
    · obtain ⟨hv, g, hg⟩ := tile_class D (xs i).1 V (by rw [← hw i]; exact hwpos i) (by rw [← hw i]; exact hlt i hi)
      exact ⟨g, fun _ => ⟨hv, hg⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose g hg using hcls
  -- parity of the number of non-right tiles
  have hab : mA D (kR + 1) + mA D (kR + 2) = Real.pi / 2 := by
    have := mA_rot D kR; linarith
  have hS : ∀ i ∈ Finset.range (r + 1), i ≤ r := fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨x, y, z, hsumx, hcount⟩ := counts (Finset.range (r + 1)) g kR (fun i => fanW F (a + i))
    (mA D (kR + 1)) (mA D (kR + 2)) (Real.pi / 2)
    (fun i hi h => by simp only; rw [hw i, (hg i (hS i hi)).2, h])
    (fun i hi h => by simp only; rw [hw i, (hg i (hS i hi)).2, h])
    (fun i hi h => by simp only; rw [hw i, (hg i (hS i hi)).2, h, hR])
  have hev := even_nonright (mA D (kR + 1)) (mA D (kR + 2)) hab hH x y z (by rw [← hsumx]; exact hsum)
  -- the spoke pattern
  set nr : ℕ → Bool := fun i => decide (g i ≠ kR) with hnr
  set cp : ℕ → Bool := fun i => decide (nsq (F.p (xs i)) = c ^ 2) with hcp
  set cq : ℕ → Bool := fun i => decide (nsq (F.q (xs i)) = c ^ 2) with hcq
  have hpat : ∀ i, i ≤ r → (g i = kR → nsq (F.p (xs i)) ≠ c ^ 2 ∧ nsq (F.q (xs i)) ≠ c ^ 2) ∧
      (g i ≠ kR → (nsq (F.p (xs i)) = c ^ 2 ∧ nsq (F.q (xs i)) ≠ c ^ 2) ∨ (nsq (F.q (xs i)) = c ^ 2 ∧ nsq (F.p (xs i)) ≠ c ^ 2)) :=
    fun i hi => vertex_pattern D F (xs i) (hg i hi).1 kR hR hαβ (g i) (hg i hi).2 hc
  have hnr' : ∀ i, i ≤ r → nr i = true → (cq i = true ↔ cp i = false) := by
    intro i hi h
    have hne : g i ≠ kR := by simpa [hnr] using h
    rcases (hpat i hi).2 hne with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [hcp, hcq, a1, a2]
  have hr' : ∀ i, i ≤ r → nr i = false → cp i = false ∧ cq i = false := by
    intro i hi h
    have heq : g i = kR := by simpa [hnr] using h
    obtain ⟨a1, a2⟩ := (hpat i hi).1 heq
    simp [hcp, hcq, a1, a2]
  have hev' : Even (∑ i ∈ Finset.range (r + 1), b2n (nr i)) := by rw [hcount]; exact hev
  have hcp0 : cp 0 = decide (nsq (F.p s) = c ^ 2) := by simp [hcp, hxs0]
  have hcqr : cq r = decide (nsq (F.q t) = c ^ 2) := by simp [hcq, hxsr]
  have key : ∃ j, j < r ∧ cq j ≠ cp (j + 1) := by
    rcases hend with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact fan_parity_fwd r nr cp cq hnr' hr' (by rw [hcp0]; simpa using e1) (by rw [hcqr]; simpa using e2) hev'
    · obtain ⟨i, hi, hne⟩ := fan_parity (r + 1) (Nat.succ_pos r) nr cp cq
        (fun i hi h => by
          have := hnr' i (by omega) h
          cases hp : cp i <;> cases hq : cq i <;> simp_all)
        (fun i hi h => hr' i (by omega) h)
        (by rw [hcp0]; simpa using e1) (by have h3 : r + 1 - 1 = r := by omega
                                           rw [h3, hcqr]; simpa using e2) hev'
      exact ⟨i, by omega, hne⟩
  obtain ⟨j, hj, hne⟩ := key
  refine ⟨a, r, j, hj, xs j, xs (j + 1), hxs j, by rw [add_assoc]; exact hxs (j + 1), ?_⟩
  by_cases h1 : nsq (F.q (xs j)) = c ^ 2 <;> by_cases h2 : nsq (F.p (xs (j + 1))) = c ^ 2 <;>
    simp [hcp, hcq, h1, h2] at hne ⊢

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.lemma71_fan
