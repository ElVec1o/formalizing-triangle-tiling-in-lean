import Mathlib
import Erdos634.Congruence
import Erdos634.CongruentAngles
import Erdos634.CornerAnglePermTarget
import Erdos634.PinPlumbing
import Erdos634.RouteOneVertexKill
import Erdos634.MarchFlank
import Erdos634.AngleSumDissection
import Erdos634.Draft.BeesonRowSect10

/-!
# Beeson map, batch 22a: R-L24 (angles at the vertices of a tiled triangle, GEOMETRIC half) and the real-dissection
vertex decomposition

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v2, Lemma 24; arXiv 1206.2229 v4, Lemma 6), Zhang,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Lemma 24: a triangle `T` is tiled by a tile with angles `(alpha, beta, gamma)`, `3 alpha + 2 beta = pi`, `alpha`
not a rational multiple of `pi`, `T` not similar to the tile.  Then no tile has its `gamma` angle at a vertex of `T`.

The arithmetic half is `Erdos634.BeesonRow.lemma24_core` / `lemma24_rest`.  The geometric half (the angle of `T` at a
vertex is a sum of tile angles) is the real fact `Dissection.sum_localAngle_eq` (no sectors); here it is wired for a real
`CongruentDissection`:

* `target_vertex_decomp`: the angle of the target at each corner is `x A0 + y A1 + z A2` (naturals), `Aj` the model angles.
  The terms `pi`, `2 pi` and `0` of the local-angle case split are excluded: `pi` and `2 pi` because every corner angle is
  `< pi`, `0` by dropping the term.
* `lemma24_real`: the printed Lemma 24, for a real `CongruentDissection`.  Labelling: model angle index `0` is `alpha`,
  index `1` is `beta` (index `2` is then `gamma = pi - alpha - beta = 2 alpha + beta` by the triangle angle sum); "T is
  similar to the tile" is read as "the three corner angles of the target are a permutation of the three model angles".
-/

open Erdos634.Geometry

namespace Erdos634.BeesonMap22a

/-- The model angle at index `j`. -/
noncomputable def mA {N : ℕ} (D : CongruentDissection N) (j : Fin 3) : ℝ :=
  cornerAngle (D.model.pts (j + 1)) (D.model.pts j) (D.model.pts (j + 2))

/-- The target angle at corner `k`. -/
noncomputable def tA {N : ℕ} (D : CongruentDissection N) (k : Fin 3) : ℝ :=
  cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))

/-- Every local angle of a tile of a congruent dissection is a model angle, `pi`, `2 pi` or `0`. -/
theorem tile_localAngle_cases {N : ℕ} (D : CongruentDissection N) (i : Fin N) (p : Plane) :
    (D.tile i).localAngle p = mA D 0 ∨ (D.tile i).localAngle p = mA D 1 ∨ (D.tile i).localAngle p = mA D 2 ∨
      (D.tile i).localAngle p = Real.pi ∨ (D.tile i).localAngle p = 2 * Real.pi ∨ (D.tile i).localAngle p = 0 := by
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) p with ⟨j, _, hval⟩ | h2 | h1 | h0
  · obtain ⟨k, hk⟩ := congruent_corner_angles (D.tiles_congruent i).symm j
    rw [hval, hk]
    fin_cases k
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
  · right; right; right; right; left; exact h2
  · right; right; right; left; exact h1
  · right; right; right; right; right; exact h0

/-- Counting lemma with a witness: if every term is `0, A, B` or `C` and some term is `C`, the sum is `xA+yB+zC` with
`z >= 1`. -/
theorem sum_with_C {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → ℝ) (A B C : ℝ)
    (h : ∀ e ∈ S, g e = 0 ∨ g e = A ∨ g e = B ∨ g e = C) (e0 : ι) (he0 : e0 ∈ S) (hC : g e0 = C) :
    ∃ x y z : ℕ, ∑ e ∈ S, g e = x * A + y * B + z * C ∧ 1 ≤ z := by
  obtain ⟨x, y, z, hs⟩ := Erdos634.PinPlumbing.sum_of_values_real (S.erase e0) g A B C
    (fun e he => h e (Finset.mem_of_mem_erase he))
  refine ⟨x, y, z + 1, ?_, by omega⟩
  rw [← Finset.add_sum_erase S g he0, hs, hC]; push_cast; ring

/-- **Geometric half (decomposition).**  The angle of the target at corner `k` is a nonnegative integral combination of
the model angles. -/
theorem target_vertex_decomp {N : ℕ} (D : CongruentDissection N) (k : Fin 3) :
    ∃ x y z : ℕ, (x : ℝ) * mA D 0 + y * mA D 1 + z * mA D 2 = tA D k := by
  classical
  have hsum := D.sum_localAngle_eq (D.target.pts k)
  rw [D.target.localAngle_vertex k] at hsum
  have hlt : tA D k < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.target k
  have hcases : ∀ e ∈ (Finset.univ : Finset (Fin N)), (D.tile e).localAngle (D.target.pts k) = 0 ∨
      (D.tile e).localAngle (D.target.pts k) = mA D 0 ∨ (D.tile e).localAngle (D.target.pts k) = mA D 1 ∨
      (D.tile e).localAngle (D.target.pts k) = mA D 2 := by
    intro e _
    have hle : (D.tile e).localAngle (D.target.pts k) ≤ tA D k := by
      have := Finset.single_le_sum (f := fun i => (D.tile i).localAngle (D.target.pts k))
        (fun i _ => (D.tile i).localAngle_nonneg _) (Finset.mem_univ e)
      simp only at this
      unfold tA; linarith
    have hpi := Real.pi_pos
    rcases tile_localAngle_cases D e (D.target.pts k) with h | h | h | h | h | h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
    · exfalso; linarith
    · exfalso; linarith
    · left; exact h
  obtain ⟨x, y, z, hxyz⟩ := Erdos634.PinPlumbing.sum_of_values_real Finset.univ
    (fun i => (D.tile i).localAngle (D.target.pts k)) _ _ _ (fun e he => by
      rcases hcases e he with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
  exact ⟨x, y, z, by rw [← hxyz]; unfold tA; exact hsum⟩

/-- The same, when some tile has its model-angle-`2` corner at the corner: then `z >= 1`. -/
theorem target_vertex_decomp_gamma {N : ℕ} (D : CongruentDissection N) (k : Fin 3) (i : Fin N)
    (hi : (D.tile i).localAngle (D.target.pts k) = mA D 2) :
    ∃ x y z : ℕ, (x : ℝ) * mA D 0 + y * mA D 1 + z * mA D 2 = tA D k ∧ 1 ≤ z := by
  classical
  have hsum := D.sum_localAngle_eq (D.target.pts k)
  rw [D.target.localAngle_vertex k] at hsum
  have hlt : tA D k < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.target k
  have hcases : ∀ e ∈ (Finset.univ : Finset (Fin N)), (D.tile e).localAngle (D.target.pts k) = 0 ∨
      (D.tile e).localAngle (D.target.pts k) = mA D 0 ∨ (D.tile e).localAngle (D.target.pts k) = mA D 1 ∨
      (D.tile e).localAngle (D.target.pts k) = mA D 2 := by
    intro e _
    have hle : (D.tile e).localAngle (D.target.pts k) ≤ tA D k := by
      have := Finset.single_le_sum (f := fun i => (D.tile i).localAngle (D.target.pts k))
        (fun i _ => (D.tile i).localAngle_nonneg _) (Finset.mem_univ e)
      simp only at this
      unfold tA; linarith
    have hpi := Real.pi_pos
    rcases tile_localAngle_cases D e (D.target.pts k) with h | h | h | h | h | h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
    · exfalso; linarith
    · exfalso; linarith
    · left; exact h
  obtain ⟨x, y, z, hxyz, hz⟩ := sum_with_C Finset.univ
    (fun i => (D.tile i).localAngle (D.target.pts k)) _ _ _ (fun e he => by
      rcases hcases e he with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))) i (Finset.mem_univ i) hi
  exact ⟨x, y, z, by rw [← hxyz]; unfold tA; exact hsum, hz⟩

theorem tA_pos {N : ℕ} (D : CongruentDissection N) (k : Fin 3) : 0 < tA D k :=
  Erdos634.MarchFlank.cornerAngle_pos D.target k

theorem mA_sum {N : ℕ} (D : CongruentDissection N) : mA D 0 + mA D 1 + mA D 2 = Real.pi := by
  have := cornerAngle_sum D.model
  unfold mA; simpa using this

theorem tA_sum {N : ℕ} (D : CongruentDissection N) : tA D 0 + tA D 1 + tA D 2 = Real.pi := by
  have := cornerAngle_sum D.target
  unfold tA; simpa using this

/-- A positive combination of positive angles is positive, so `x + y + z >= 1`. -/
theorem pos_count {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x y z : ℕ)
    (h : (x : ℝ) * a + y * b + z * c = t) (ht : 0 < t) : 1 ≤ x + y + z := by
  by_contra hcon
  have hx : x = 0 := by omega
  have hy : y = 0 := by omega
  have hz : z = 0 := by omega
  subst hx hy hz
  simp at h; linarith

/-- The cyclic relabelling used to turn "corner `k` has the model angle `2`" into a permutation. -/
noncomputable def cperm (c : Fin 3 → Fin 3) (hc : Function.Injective c) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc)

/-- **Lemma 24 (Beeson-Rosu), real dissection.**  `D` a congruent dissection of the triangle `D.target`; model angle `0`
is `alpha`, index `1` is `beta`, `3 alpha + 2 beta = pi`, `alpha` not a rational multiple of `pi`; the target is not
similar to the tile (its corner angles are no permutation of the model angles).  Then no tile has its `gamma` (model
index `2`) corner at a vertex of the target. -/
theorem lemma24_real {N : ℕ} (D : CongruentDissection N) (h3 : 3 * mA D 0 + 2 * mA D 1 = Real.pi)
    (H1 : ¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi)
    (hns : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ m, tA D m = mA D (σ m))
    (k : Fin 3) (i : Fin N) (j : Fin 3) (hv : (D.tile i).pts j = D.target.pts k)
    (hγ : cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = mA D 2) : False := by
  have hloc : (D.tile i).localAngle (D.target.pts k) = mA D 2 := by
    rw [← hv, Tri.localAngle_vertex]; exact hγ
  have hα := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hγpos := Erdos634.MarchFlank.cornerAngle_pos D.model 2
  have hγe : mA D 2 = 2 * mA D 0 + mA D 1 := by
    have := mA_sum D; linarith
  have hαp : 0 < mA D 0 := hα
  have hβp : 0 < mA D 1 := hβ
  have hγp : 0 < mA D 2 := hγpos
  obtain ⟨x, y, z, hxyz, hz⟩ := target_vertex_decomp_gamma D k i hloc
  obtain ⟨x1, y1, z1, h1⟩ := target_vertex_decomp D (k + 1)
  obtain ⟨x2, y2, z2, h2⟩ := target_vertex_decomp D (k + 2)
  have c1 := pos_count hαp hβp hγp x1 y1 z1 h1 (tA_pos D (k + 1))
  have c2 := pos_count hαp hβp hγp x2 y2 z2 h2 (tA_pos D (k + 2))
  have hall : ∀ k : Fin 3, tA D k + tA D (k + 1) + tA D (k + 2) = Real.pi := by
    intro k
    have hh := tA_sum D
    have hcase : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases hcase k with rfl | rfl | rfl
    · simpa using hh
    · have e1 : (1 : Fin 3) + 1 = 2 := rfl
      have e2 : (1 : Fin 3) + 2 = 0 := rfl
      rw [e1, e2]; linarith
    · have e1 : (2 : Fin 3) + 1 = 0 := rfl
      have e2 : (2 : Fin 3) + 2 = 1 := rfl
      rw [e1, e2]; linarith
  have hksum := hall k
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  -- coefficient form
  have hcore := Erdos634.BeesonRow.lemma24_core (mA D 0) (mA D 1) h3 H1 (x1 + 2 * z1 + (x2 + 2 * z2)) (y1 + z1 + (y2 + z2))
    (x + 2 * z') (y + z') (by omega) (by
      push_cast
      have : tA D k = ((2 * mA D 0 + mA D 1) + (((x + 2 * z' : ℕ) : ℝ) * mA D 0 + ((y + z' : ℕ) : ℝ) * mA D 1)) := by
        rw [← hxyz, hγe]; push_cast; ring
      push_cast at this
      have h1' := h1; have h2' := h2
      rw [hγe] at h1' h2'
      linarith)
  obtain ⟨hp, hq, hr, hs⟩ := hcore
  have hz'0 : z' = 0 := by omega
  have hx0 : x = 0 := by omega
  have hy0 : y = 0 := by omega
  subst hz'0 hx0 hy0
  have hk : tA D k = mA D 2 := by rw [← hxyz]; simp
  -- the other two angles
  have hrest := Erdos634.BeesonRow.lemma24_rest (mA D 0) (mA D 1) h3 H1 (x1 + 2 * z1) (y1 + z1) (x2 + 2 * z2) (y2 + z2)
    (by omega) (by omega) (by
      rw [hγe] at h1 h2 hk
      push_cast
      linarith [hall k])
  -- build the permutation
  apply hns
  have cs : ∀ k : Fin 3, k + 1 - k = 1 ∧ k + 2 - k = 2 ∧ k - k = 0 := by decide
  have tA1 : tA D (k + 1) = ((x1 + 2 * z1 : ℕ) : ℝ) * mA D 0 + ((y1 + z1 : ℕ) : ℝ) * mA D 1 := by
    rw [← h1, hγe]; push_cast; ring
  have tA2 : tA D (k + 2) = ((x2 + 2 * z2 : ℕ) : ℝ) * mA D 0 + ((y2 + z2 : ℕ) : ℝ) * mA D 1 := by
    rw [← h2, hγe]; push_cast; ring
  have hm0 : ∀ k m : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2 := by decide
  have hm := hm0 k
  rcases hrest with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · have e1 : tA D (k + 1) = mA D 0 := by rw [tA1, a1, a2]; simp
    have e2 : tA D (k + 2) = mA D 1 := by rw [tA2, a3, a4]; simp
    let c : Fin 3 → Fin 3 := ![2, 0, 1]
    have hc : Function.Injective c := by decide
    have hσ : ∀ m, ((Equiv.subRight k).trans (cperm c hc)) m = c (m - k) := fun m => rfl
    refine ⟨(Equiv.subRight k).trans (cperm c hc), ?_⟩
    intro m
    rcases hm m with h | h | h
    · rw [h, hσ, (cs k).2.2]; exact hk
    · rw [h, hσ, (cs k).1]; exact e1
    · rw [h, hσ, (cs k).2.1]; exact e2
  · have e1 : tA D (k + 1) = mA D 1 := by rw [tA1, a1, a2]; simp
    have e2 : tA D (k + 2) = mA D 0 := by rw [tA2, a3, a4]; simp
    let c : Fin 3 → Fin 3 := ![2, 1, 0]
    have hc : Function.Injective c := by decide
    have hσ : ∀ m, ((Equiv.subRight k).trans (cperm c hc)) m = c (m - k) := fun m => rfl
    refine ⟨(Equiv.subRight k).trans (cperm c hc), ?_⟩
    intro m
    rcases hm m with h | h | h
    · rw [h, hσ, (cs k).2.2]; exact hk
    · rw [h, hσ, (cs k).1]; exact e1
    · rw [h, hσ, (cs k).2.1]; exact e2

end Erdos634.BeesonMap22a

#print axioms Erdos634.BeesonMap22a.lemma24_real
#print axioms Erdos634.BeesonMap22a.target_vertex_decomp
