import Erdos634.Draft.BeesonMap22a

/-!
# Beeson map, batch 22b: T-L7 (pigeonhole core on the tiles along a side) and T-L8 (boundary-vertex fact)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 7 and 8), Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* Printed Lemma 7 (`gamma > pi/2`; the tiles along a side `PQ` have no `c` side on `PQ`; then a tile has its `gamma` angle at
  `P` or `Q`).  The proof has a geometric part (each such tile has its `gamma` at an endpoint of its own edge; its edges cut
  `PQ` into `n` pieces) and a combinatorial/angle part.  Here the angle and counting parts are real:
  `at_most_one_obtuse` (two angles `> pi/2` at a boundary non-corner point of a real dissection exceed `pi`),
  `chain_pigeonhole` (the pigeonhole on `n` edges), and `l7_real`, which combines them for a real `CongruentDissection`.
  NOT included: that the tiles with a side on `PQ` form such a chain with `gamma` at an end of the tile's edge
  (hypotheses `hrange`, `hg` of `l7_real`).
* Printed Lemma 8: the opening "fact about boundary vertices" is `l8_boundary_vertex`: at a boundary non-corner vertex with a
  `gamma` angle, exactly the angles `alpha, beta, gamma` occur (needs `gamma > pi/2` and `alpha/beta` irrational).  NOT
  included: the north/north-west argument that yields two `c` edges on `AC`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a

namespace Erdos634.BeesonMap22b

/-- Two tiles with local angle `> pi/2` at a boundary non-corner point are impossible (angle sum `pi`). -/
theorem at_most_one_obtuse {N : ℕ} (D : Dissection N) {p : Plane} (hp : p ∈ frontier D.target.carrier)
    (hv : p ∉ Set.range D.target.pts) {i j : Fin N} (hij : i ≠ j)
    (hi : Real.pi / 2 < (D.tile i).localAngle p) (hj : Real.pi / 2 < (D.tile j).localAngle p) : False := by
  classical
  have hsum := Erdos634.PinPlumbing.pin_angle_sum D hp hv
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (D.tile k).localAngle p)
    (Finset.subset_univ {i, j}) (fun k _ _ => (D.tile k).localAngle_nonneg p)
  rw [Finset.sum_pair hij] at h2
  simp only at h2
  linarith

/-- The pigeonhole of printed Lemma 7: `n >= 1` edges, the `t`-th with chosen endpoint `e t in {t, t+1}`; if two edges
choosing the same inner position is impossible, some edge chooses an end position `0` or `n`. -/
theorem chain_pigeonhole (n : ℕ) (hn : 0 < n) (e : Fin n → ℕ) (hrange : ∀ t : Fin n, e t = t ∨ e t = t + 1)
    (hinj : ∀ t t' : Fin n, t ≠ t' → e t = e t' → e t = 0 ∨ e t = n) : ∃ t, e t = 0 ∨ e t = n := by
  by_contra hcon
  push Not at hcon
  have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin n)), e t ∈ Finset.Icc 1 (n - 1) := by
    intro t _
    have h1 := hcon t
    have h2 := hrange t
    have h3 := t.isLt
    simp only [Finset.mem_Icc]
    omega
  have hinjOn : Set.InjOn e (Finset.univ : Finset (Fin n)) := by
    intro t _ t' _ h
    by_contra hne
    have := hinj t t' hne h
    have h1 := hcon t
    omega
  have hcard := Finset.card_le_card_of_injOn e hmaps hinjOn
  simp at hcard
  omega

/-- **Lemma 7 (Beeson), real-dissection core.**  `gamma = mA D 2 > pi/2`.  `p 0, ..., p n` are the consecutive vertices on the
side `PQ` (`p 0 = P`, `p n = Q`), the inner ones boundary non-corner points of the target; tile `tau t` has its `gamma`
angle at `p (e t)`, `e t in {t, t+1}`, the tiles `tau t` pairwise distinct.  Then some tile has its `gamma` angle at `P` or
`Q`. -/
theorem l7_real {N n : ℕ} (hn : 0 < n) (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2)
    (p : Fin (n + 1) → Plane)
    (hint : ∀ q : Fin (n + 1), 0 < q.val → q.val < n →
      p q ∈ frontier D.target.carrier ∧ p q ∉ Set.range D.target.pts)
    (τ : Fin n → Fin N) (hτ : Function.Injective τ) (e : Fin n → ℕ)
    (hrange : ∀ t : Fin n, e t = t ∨ e t = t + 1)
    (hg : ∀ t : Fin n, ∃ q : Fin (n + 1), q.val = e t ∧ (D.tile (τ t)).localAngle (p q) = mA D 2) :
    ∃ (t : Fin n) (q : Fin (n + 1)), (q.val = 0 ∨ q.val = n) ∧ (D.tile (τ t)).localAngle (p q) = mA D 2 := by
  have hinj : ∀ t t' : Fin n, t ≠ t' → e t = e t' → e t = 0 ∨ e t = n := by
    intro t t' htt he
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq, hqa⟩ := hg t
    obtain ⟨q', hq', hqa'⟩ := hg t'
    have hqq : q = q' := Fin.ext (by omega)
    subst hqq
    obtain ⟨hf, hv⟩ := hint q (by omega) (by have := q.isLt; omega)
    exact at_most_one_obtuse D.toDissection hf hv (hτ.ne htt) (by rw [hqa]; exact hγ) (by rw [hqa']; exact hγ)
  obtain ⟨t, ht⟩ := chain_pigeonhole n hn e hrange hinj
  obtain ⟨q, hq, hqa⟩ := hg t
  exact ⟨t, q, by omega, hqa⟩

/-- Non-vacuity of the counting core: `n = 2` edges, ends chosen at `0` and `1`; the conclusion's end is `0`. -/
example : ∃ t : Fin 2, (![0, 1] : Fin 2 → ℕ) t = 0 ∨ (![0, 1] : Fin 2 → ℕ) t = 2 := ⟨0, Or.inl rfl⟩

/-- **Lemma 8, opening fact (Beeson).**  At a boundary non-corner vertex carrying a `gamma` angle (`gamma > pi/2`,
`alpha/beta` irrational) the angles are exactly `alpha + beta + gamma = pi`: multiplicities `(1, 1, 1)`. -/
theorem l8_boundary_vertex {N : ℕ} (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1) {p : Plane} (hp : p ∈ frontier D.target.carrier)
    (hv : p ∉ Set.range D.target.pts) (i : Fin N) (hi : (D.tile i).localAngle p = mA D 2) :
    ∃ x y z : ℕ, x = 1 ∧ y = 1 ∧ z = 1 ∧ (x : ℝ) * mA D 0 + y * mA D 1 + z * mA D 2 = Real.pi := by
  classical
  have hsum := Erdos634.PinPlumbing.pin_angle_sum D.toDissection hp hv
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hγp : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
  have hγlt : mA D 2 < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model 2
  have hmsum := mA_sum D
  have hcases : ∀ e ∈ (Finset.univ : Finset (Fin N)), (D.tile e).localAngle p = 0 ∨
      (D.tile e).localAngle p = mA D 0 ∨ (D.tile e).localAngle p = mA D 1 ∨ (D.tile e).localAngle p = mA D 2 := by
    intro e _
    have hle : (D.tile e).localAngle p ≤ Real.pi := by
      have := Finset.single_le_sum (f := fun i => (D.tile i).localAngle p)
        (fun i _ => (D.tile i).localAngle_nonneg _) (Finset.mem_univ e)
      simp only at this
      linarith
    have hpi := Real.pi_pos
    -- a value `pi` plus the positive `gamma` of tile `i` would exceed `pi`
    have hnotpi : (D.tile e).localAngle p ≠ Real.pi := by
      intro hpe
      by_cases hei : e = i
      · subst hei; rw [hi] at hpe; linarith
      · have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (D.tile k).localAngle p)
          (Finset.subset_univ {e, i}) (fun k _ _ => (D.tile k).localAngle_nonneg p)
        rw [Finset.sum_pair hei] at h2
        simp only at h2
        rw [hpe, hi] at h2
        linarith
    rcases tile_localAngle_cases D e p with h | h | h | h | h | h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
    · exact absurd h hnotpi
    · exfalso; linarith
    · left; exact h
  obtain ⟨x, y, z, hxyz, hz⟩ := sum_with_C Finset.univ (fun i => (D.tile i).localAngle p) _ _ _
    (fun e he => by
      rcases hcases e he with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))) i (Finset.mem_univ i) hi
  rw [hsum] at hxyz
  have hz1 : z = 1 := by
    by_contra hne
    have hz2 : (2 : ℝ) ≤ z := by
      have : 2 ≤ z := by omega
      exact_mod_cast this
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    nlinarith [mul_nonneg hx0 hα.le, mul_nonneg hy0 hβ.le]
  subst hz1
  have key : ((x : ℝ) - 1) * mA D 0 = (1 - (y : ℝ)) * mA D 1 := by
    push_cast at hxyz; nlinarith
  by_cases hx1 : (x : ℝ) = 1
  · have hy : (y : ℝ) = 1 := by
      rw [hx1] at key
      have : (1 - (y : ℝ)) * mA D 1 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hβ.ne'
    refine ⟨x, y, 1, by exact_mod_cast hx1, by exact_mod_cast hy, rfl, ?_⟩
    exact hxyz.symm
  · exfalso
    apply hirr
    have hd : ((x : ℝ) - 1) ≠ 0 := fun h => hx1 (by linarith)
    refine ⟨((1 - (y : ℚ)) / ((x : ℚ) - 1)), ?_⟩
    push_cast
    field_simp
    linarith

end Erdos634.BeesonMap22b

#print axioms Erdos634.BeesonMap22b.l7_real
#print axioms Erdos634.BeesonMap22b.l8_boundary_vertex
