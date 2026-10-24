import Erdos634.Draft.BeesonFan8Wall2
import Erdos634.Draft.BeesonFan6Close
import Erdos634.Draft.BeesonMap22a

/-!
# SpokeLabels 8, part 5: exactly three tiles at a side vertex carrying `beta` and `gamma`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8 opening fact), Beeson-Rosu Lemma 31, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`side_vertex_three_tiles`: `Q` on the frontier of the target, not a corner, two distinct tiles with `beta` and `gamma` (`gamma > pi/2`) at `Q`, `alpha/beta` irrational.
Then exactly three tiles have positive local angle at `Q`, the third has `alpha`, and `card (AtV D Q) = 3`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem sum_counts {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → ℝ) (A B C : ℝ)
    (h : ∀ e ∈ S, g e = A ∨ g e = B ∨ g e = C) :
    ∃ x y z : ℕ, ∑ e ∈ S, g e = x * A + y * B + z * C ∧ x + y + z = S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, y, z, hs, hc⟩ := ih (fun e he => h e (Finset.mem_insert_of_mem he))
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rcases h a (Finset.mem_insert_self a s) with h1 | h1 | h1
    · exact ⟨x + 1, y, z, by rw [h1, hs]; push_cast; ring, by omega⟩
    · exact ⟨x, y + 1, z, by rw [h1, hs]; push_cast; ring, by omega⟩
    · exact ⟨x, y, z + 1, by rw [h1, hs]; push_cast; ring, by omega⟩

theorem localAngle_pos_of_mem (D : Dissection N) {Q : Plane} (hQ : Q ∈ frontier D.target.carrier) (i : Fin N)
    (hi : Q ∈ (D.tile i).carrier) : 0 < (D.tile i).localAngle Q := by
  have hint : Q ∉ interior (D.tile i).carrier := by
    intro h
    have : Q ∈ interior D.target.carrier := by
      refine interior_mono ?_ h
      rw [← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) i
    exact hQ.2 this
  obtain ⟨p, q, hs, -, hw, -⟩ := local_sector (D.tile i) hi hint
  rw [← hw]; exact wd_pos hs

theorem side_vertex_three_tiles (D : CongruentDissection N) {Q : Plane} (hQ : Q ∈ frontier D.target.carrier)
    (hv : Q ∉ Set.range D.target.pts) (t1 t3 : Fin N) (h13 : t1 ≠ t3)
    (h1 : (D.tile t1).localAngle Q = mA D 1) (h3 : (D.tile t3).localAngle Q = mA D 2)
    (hγ : Real.pi / 2 < mA D 2) (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1) :
    ∃ z : Fin N, z ≠ t1 ∧ z ≠ t3 ∧ (D.tile z).localAngle Q = mA D 0 ∧
      (∀ i, Q ∈ (D.tile i).carrier ↔ (i = t1 ∨ i = t3 ∨ i = z)) := by
  classical
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hγp : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
  have hsum := mA_sum D
  have hpi := Real.pi_pos
  set S : Finset (Fin N) := Finset.univ.filter (fun i => 0 < (D.tile i).localAngle Q) with hS
  have hmemS : ∀ i, i ∈ S ↔ 0 < (D.tile i).localAngle Q := by intro i; simp [hS]
  have hzero : ∀ i, i ∉ S → (D.tile i).localAngle Q = 0 := by
    intro i hi
    have := (Tri.localAngle_nonneg (D.tile i) Q)
    have h' : ¬ 0 < (D.tile i).localAngle Q := fun h => hi ((hmemS i).mpr h)
    linarith [not_lt.mp h']
  have htot : ∑ i ∈ S, (D.tile i).localAngle Q = Real.pi := by
    have := D.sum_localAngle_eq Q
    rw [D.target.localAngle_frontier hQ hv] at this
    rw [← this]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi)
  have ht1 : t1 ∈ S := (hmemS _).mpr (by rw [h1]; exact hβ)
  have ht3 : t3 ∈ S := (hmemS _).mpr (by rw [h3]; exact hγp)
  -- values of the angles of the tiles of S
  have hval : ∀ i ∈ S, (D.tile i).localAngle Q = mA D 0 ∨ (D.tile i).localAngle Q = mA D 1 ∨ (D.tile i).localAngle Q = mA D 2 := by
    intro i hi
    have hpos := (hmemS i).mp hi
    have hle : (D.tile i).localAngle Q ≤ Real.pi := by
      rw [← htot]
      exact Finset.single_le_sum (f := fun i => (D.tile i).localAngle Q) (fun j _ => Tri.localAngle_nonneg _ _) hi
    rcases tile_localAngle_cases D i Q with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso
      -- angle pi plus another positive angle exceeds pi
      by_cases hi1 : i = t1
      · subst hi1
        have := Erdos634.BeesonFan6.pair_le_pi_frontier D.toDissection hQ h13
        linarith
      · have := Erdos634.BeesonFan6.pair_le_pi_frontier D.toDissection hQ hi1
        rw [h, h1] at this; linarith
    · exfalso; linarith
    · exfalso; linarith
  -- count on S without t3
  obtain ⟨x, y, z, hxs, hxc⟩ := sum_counts (S.erase t3) (fun i => (D.tile i).localAngle Q) (mA D 0) (mA D 1) (mA D 2)
    (fun i hi => hval i (Finset.mem_of_mem_erase hi))
  have herase : ∑ i ∈ S.erase t3, (D.tile i).localAngle Q = mA D 0 + mA D 1 := by
    have := Finset.add_sum_erase S (fun i => (D.tile i).localAngle Q) ht3
    simp only at this
    linarith
  rw [herase] at hxs
  have hz0 : z = 0 := by
    by_contra hz
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    nlinarith [mul_nonneg hx0 hα.le, mul_nonneg hy0 hβ.le]
  subst hz0
  simp only [Nat.cast_zero, zero_mul, add_zero] at hxs
  have hx1 : x = 1 := by
    by_contra hx
    apply hirr
    have hxne : ((x : ℝ) - 1) ≠ 0 := by
      intro h; apply hx; have : (x : ℝ) = 1 := by linarith
      exact_mod_cast this
    refine ⟨((1 : ℚ) - y) / ((x : ℚ) - 1), ?_⟩
    push_cast
    field_simp
    nlinarith [hxs]
  subst hx1
  have hy1 : y = 1 := by
    have : ((y : ℝ) - 1) * mA D 1 = 0 := by simp at hxs; linarith
    rcases mul_eq_zero.mp this with h | h
    · have : (y : ℝ) = 1 := by linarith
      exact_mod_cast this
    · exact absurd h hβ.ne'
  subst hy1
  have hcard : (S.erase t3).card = 2 := by omega
  rw [Finset.card_erase_of_mem ht3] at hcard
  have hSc : S.card = 3 := by omega
  -- the third tile
  have hS' : (S.erase t3).erase t1 ∈ ({S.erase t3 |>.erase t1} : Set (Finset (Fin N))) := rfl
  have hc1 : ((S.erase t3).erase t1).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h13, ht1⟩)]; omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
  have hzmem : z ∈ (S.erase t3).erase t1 := by rw [hz]; simp
  have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzmem)
  have hz3 : z ≠ t3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzmem)).1
  have hz1 : z ≠ t1 := (Finset.mem_erase.mp hzmem).1
  have hall : ∀ i, i ∈ S ↔ (i = t1 ∨ i = t3 ∨ i = z) := by
    intro i
    constructor
    · intro hi
      by_cases a : i = t3
      · exact Or.inr (Or.inl a)
      by_cases b : i = t1
      · exact Or.inl b
      have : i ∈ (S.erase t3).erase t1 := Finset.mem_erase.mpr ⟨b, Finset.mem_erase.mpr ⟨a, hi⟩⟩
      rw [hz] at this
      exact Or.inr (Or.inr (Finset.mem_singleton.mp this))
    · rintro (rfl | rfl | rfl)
      · exact ht1
      · exact ht3
      · exact hzS
  refine ⟨z, hz1, hz3, ?_, ?_⟩
  · -- the angle of z by the total
    have hS3 : S = {t1, t3, z} := by
      ext i; rw [hall]; simp
    rw [hS3, Finset.sum_insert (by simp [h13, hz1.symm]), Finset.sum_pair hz3.symm, h1, h3] at htot
    linarith
  · intro i
    constructor
    · intro hi
      have := localAngle_pos_of_mem D.toDissection hQ i hi
      exact (hall i).mp ((hmemS i).mpr this)
    · intro hi
      have hiS := (hall i).mpr hi
      by_contra hn
      have := Tri.localAngle_eq_zero_of_not_mem (D.tile i) hn
      have := (hmemS i).mp hiS
      linarith

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.side_vertex_three_tiles
