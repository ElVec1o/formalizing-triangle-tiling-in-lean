import Erdos634.Draft.BeesonRF18D
import Erdos634.Draft.BeesonL84A
import Erdos634.Draft.BeesonL84P

/-!
# Beeson-Zhang (arXiv 2604.01314v1) Lemma 3.1 / Beeson 1206.1974 v7 Lemma 12.2 on a real vertex: the half-fan has a mismatched ray with vertices (chunk A)

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 3.1, Table 2), Michael Beeson (1206.1974 v7, Lemma 12.2; model `BeesonRF20B.lemma15_fan_v`), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`lemma122_fan_v`: `lemma15_fan_v` for the tile with `gamma = mA D kR = 2 pi / 3` (`alpha = mA D (kR+1)` irrational multiple of `pi`; `c = dist (pts (kR+1)) (pts (kR+2))` the side opposite `gamma`).  In a half-fan (angle sum `pi`)
whose end spokes carry a `c`-length edge on exactly one side, two consecutive real tiles `y, z` with vertices at `V` have a `c`-length edge on exactly one side of their common ray, and `0 < crs (F.p s) (F.q y)`.
This is the fan-ordering layer (B1) at a real vertex: the ordering of the tiles at `V` is the cyclic `ExtFan` (`F.hP`: consecutive sectors share a ray), the parity step is `counts` + `even_nonright_obt` + `fan_parity`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71 Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL84

namespace Erdos634.Draft.BeesonRF25

variable {N : ℕ}

open scoped Classical in
theorem lemma122_fan_v (D : CongruentDissection N) {V : Plane} (F : ExtFan D.toDissection V Empty) (kR : Fin 3)
    (hR : mA D kR = 2 * Real.pi / 3)
    (hirr : ¬ ∃ q : ℚ, mA D (kR + 1) = (q : ℝ) * Real.pi) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2)))
    (s t : AtV D.toDissection V) {u : V2} (hs : Par (F.p s) u) (ht : Par (F.q t) (-u.1, -u.2))
    (hvs : ∃ k, (D.tile s.1).pts k = V)
    (hend : (nsq (F.p s) ≠ c ^ 2 ∧ nsq (F.q t) = c ^ 2) ∨ (nsq (F.p s) = c ^ 2 ∧ nsq (F.q t) ≠ c ^ 2)) :
    ∃ a r j : ℕ, j < r ∧ ∃ y z : AtV D.toDissection V, F.e (a + j) = Sum.inl y ∧ F.e (a + j + 1) = Sum.inl z ∧
      ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) ∧
      (∃ k, (D.tile y.1).pts k = V) ∧ (∃ k, (D.tile z.1).pts k = V) ∧ 0 < crs (F.p s) (F.q y) := by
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
  have hab : mA D (kR + 1) + mA D (kR + 2) = Real.pi / 3 := by
    have := mA_rot D kR; linarith
  have hS : ∀ i ∈ Finset.range (r + 1), i ≤ r := fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨x, y, z, hsumx, hcount⟩ := counts (Finset.range (r + 1)) g kR (fun i => fanW F (a + i))
    (mA D (kR + 1)) (mA D (kR + 2)) (2 * Real.pi / 3)
    (fun i hi h => by simp only; rw [hw i, (hg i (hS i hi)).2, h])
    (fun i hi h => by simp only; rw [hw i, (hg i (hS i hi)).2, h])
    (fun i hi h => by simp only; rw [hw i, (hg i (hS i hi)).2, h, hR])
  have hev := even_nonright_obt (mA D (kR + 1)) (mA D (kR + 2)) hab hirr x y z (by rw [← hsumx]; exact hsum)
  -- the spoke pattern
  set nr : ℕ → Bool := fun i => decide (g i ≠ kR) with hnr
  set cp : ℕ → Bool := fun i => decide (nsq (F.p (xs i)) = c ^ 2) with hcp
  set cq : ℕ → Bool := fun i => decide (nsq (F.q (xs i)) = c ^ 2) with hcq
  have hpat : ∀ i, i ≤ r → (g i = kR → nsq (F.p (xs i)) ≠ c ^ 2 ∧ nsq (F.q (xs i)) ≠ c ^ 2) ∧
      (g i ≠ kR → (nsq (F.p (xs i)) = c ^ 2 ∧ nsq (F.q (xs i)) ≠ c ^ 2) ∨ (nsq (F.q (xs i)) = c ^ 2 ∧ nsq (F.p (xs i)) ≠ c ^ 2)) :=
    fun i hi => vertex_pattern_obt D F (xs i) (hg i hi).1 kR hR (g i) (hg i hi).2 hc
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
  have hcr : 0 < crs (F.p s) (F.q (xs j)) := by
    have h := fan_crs_pos F a r j hj hsum
    have e1 : fanP F a = F.p s := by unfold fanP; rw [hea]; rfl
    have e2 : fanQ F (a + j) = F.q (xs j) := by unfold fanQ; rw [hxs j]; rfl
    rwa [e1, e2] at h
  refine ⟨a, r, j, hj, xs j, xs (j + 1), hxs j, by rw [add_assoc]; exact hxs (j + 1), ?_,
    (hg j hj.le).1, (hg (j + 1) hj).1, hcr⟩
  by_cases h1 : nsq (F.q (xs j)) = c ^ 2 <;> by_cases h2 : nsq (F.p (xs (j + 1))) = c ^ 2 <;>
    simp [hcp, hcq, h1, h2] at hne ⊢

end Erdos634.Draft.BeesonRF25

#print axioms Erdos634.Draft.BeesonRF25.lemma122_fan_v
