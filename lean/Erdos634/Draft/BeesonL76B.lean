import Erdos634.Draft.BeesonL76A

/-!
# Beeson 1206.1974 v7, boundary version of Lemma 7.1, chunk B: the real tiles of a side fan form a half-fan of angle sum `pi`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1, Cor 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`side_half_fan`: for a fan `F : ExtFan D V Unit` at a vertex `V` on the interior of a side (one virtual sector, the exterior half-plane), the `n`
real tiles occupy the positions `v+1, ..., v+n` after the virtual sector at `v`; the first tile `s` has `F.p s` parallel to `F.qe ()`, the last tile `t` has
`F.q t` parallel to `F.pe ()` (the two directions along the side), the angle sum is exactly `pi`, and all positions are tiles.  This is the input of
`lemma71_fan_data` (chunk A).
-/

open scoped Classical

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonL71

variable {N : ℕ}

theorem side_half_fan (D : Dissection N) {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V)
    (hn : 0 < Fintype.card (AtV D V)) :
    ∃ (s t : AtV D V) (a r : ℕ), Par (F.p s) (F.qe ()) ∧ Par (F.pe ()) (F.q t) ∧ F.e a = Sum.inl s ∧ F.e (a + r) = Sum.inl t ∧
      ∑ i ∈ Finset.range (r + 1), fanW F (a + i) = Real.pi ∧ ∀ i, ∃ y : AtV D V, i ≤ r → F.e (a + i) = Sum.inl y := by
  set C := Fintype.card (AtV D V ⊕ Unit) with hC
  set n := Fintype.card (AtV D V) with hnn
  have hCn : C = n + 1 := by rw [hC, Fintype.card_sum, Fintype.card_unit]
  have hCpos : 0 < C := by omega
  obtain ⟨v, hv, hev⟩ := F.hsurj (Sum.inr ())
  have hmod : ∀ k, F.e k = F.e (k % C) := fun k => e_mod F.e F.hper hCpos k
  have hinj' : ∀ i j, i < C → j < C → F.e (v + i) = F.e (v + j) → i = j := by
    intro i j hi hj hij
    rw [hmod (v + i), hmod (v + j)] at hij
    have := F.hinj (Set.mem_Iio.mpr (Nat.mod_lt _ hCpos)) (Set.mem_Iio.mpr (Nat.mod_lt _ hCpos)) hij
    have h2 : (v + i) % C = (v + j) % C := this
    rcases lt_trichotomy i j with h | h | h
    · exfalso
      have := (Nat.modEq_iff_dvd' (by omega : v + i ≤ v + j)).mp h2
      have h5 : v + j - (v + i) = j - i := by omega
      rw [h5] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    · exact h
    · exfalso
      have := (Nat.modEq_iff_dvd' (by omega : v + j ≤ v + i)).mp h2.symm
      have h5 : v + i - (v + j) = i - j := by omega
      rw [h5] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have hreal : ∀ j, 1 ≤ j → j ≤ n → ∃ y : AtV D V, F.e (v + j) = Sum.inl y := by
    intro j h1 h2
    rcases hj : F.e (v + j) with y | u
    · exact ⟨y, rfl⟩
    · exfalso
      have hu : F.e (v + j) = F.e (v + 0) := by rw [hj, add_zero, hev]
      have := hinj' j 0 (by omega) (by omega) hu
      omega
  -- weights
  set w : AtV D V ⊕ Unit → ℝ := fun o => wd (Sum.elim F.p F.pe o) (Sum.elim F.q F.qe o) with hw
  have hwfan : ∀ k, fanW F k = w (F.e k) := fun k => rfl
  have hT : ∑ s : AtV D V, wd (F.p s) (F.q s) = Real.pi := by
    rw [tiles_angle_sum D V F.p F.q F.hwd, D.sum_localAngle_eq V, localAngle_of_edge_coords D.target m V h0 hpos]
  have hvirt : w (Sum.inr ()) = Real.pi := by
    have hsum := F.hsum
    rw [hT, Fintype.sum_unique] at hsum
    have : (default : Unit) = () := rfl
    rw [this] at hsum
    show wd (F.pe ()) (F.qe ()) = Real.pi
    linarith
  have htot : ∑ o, w o = 2 * Real.pi := by
    rw [Fintype.sum_sum_type]
    simpa [hw] using F.hsum
  have hall : ∑ i ∈ Finset.range C, fanW F (v + i) = 2 * Real.pi := by
    have himg : (Finset.range C).image (fun i => F.e (v + i)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn]
      · simp [hC]
      · intro i hi j hj hij
        exact hinj' i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    have e0 : ∑ i ∈ Finset.range C, fanW F (v + i) = ∑ i ∈ Finset.range C, w (F.e (v + i)) :=
      Finset.sum_congr rfl (fun i _ => hwfan _)
    rw [e0, ← htot, ← Finset.sum_image (f := w) (g := fun i => F.e (v + i))
      (fun i hi j hj hij => hinj' i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij), himg]
  have hfv : fanW F v = Real.pi := by rw [hwfan, hev]; exact hvirt
  have hrange : ∑ i ∈ Finset.range n, fanW F (v + 1 + i) = Real.pi := by
    rw [hCn, Finset.sum_range_succ'] at hall
    have e1 : ∑ i ∈ Finset.range n, fanW F (v + (i + 1)) = ∑ i ∈ Finset.range n, fanW F (v + 1 + i) :=
      Finset.sum_congr rfl (fun i _ => by rw [show v + (i + 1) = v + 1 + i by omega])
    rw [e1, add_zero] at hall
    linarith
  -- first and last tile
  obtain ⟨s, hs⟩ := hreal 1 le_rfl (by omega)
  obtain ⟨t, ht⟩ := hreal n (by omega) le_rfl
  have hP1 := F.hP v
  rw [hev, hs] at hP1
  have hP2 := F.hP (v + n)
  have hvn : F.e (v + n + 1) = Sum.inr () := by
    rw [show v + n + 1 = v + C by omega, F.hper, hev]
  rw [hvn, ht] at hP2
  refine ⟨s, t, v + 1, n - 1, hP1, hP2, hs, ?_, ?_, ?_⟩
  · rw [show v + 1 + (n - 1) = v + n by omega]; exact ht
  · rw [show n - 1 + 1 = n by omega]; exact hrange
  · intro i
    by_cases hi : i ≤ n - 1
    · obtain ⟨y, hy⟩ := hreal (1 + i) (by omega) (by omega)
      exact ⟨y, fun _ => by rw [← add_assoc] at hy; exact hy⟩
    · exact ⟨s, fun h => absurd h hi⟩

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.side_half_fan
