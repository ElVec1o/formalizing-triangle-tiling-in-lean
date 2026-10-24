import Mathlib
import Erdos634.Draft.BeesonZ61A
import Erdos634.Draft.BeesonFan7Types

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Table 2 on a real `CongruentDissection`: the vertex classification

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Sect. 2.2, Table 2 and the sentence "any vertex must be either a vertex A, B, C of the big
triangle, a pi-, or a 2pi-vertex"), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Setting: `D : CongruentDissection N`; model angles `mA D k` (corpus convention); `sig D i` is the vertex permutation of tile `i` of `tile_sigma`
(`localAngle (pts (sig k)) = mA k`); `cp D i k = pts (sig k)` is the tile's corner of kind `k`; `nk D p k` = number of tiles whose kind-`k` corner is `p`.

* `sum_decomp`: at any point `p`, the tiles' local angles sum to `sum_k nk p k * mA k + m * pi` (`m` counts tiles with `p` interior to an edge, twice for
  an interior tile).
* `vertex_type`: if `p` is a vertex of some tile and `p` is an interior point of the target, or a boundary point that is not a target vertex, and
  `(mA (rho 0), mA (rho 1), mA (rho 2)) = (alpha, beta, 2 pi / 3)` with `alpha` not a rational multiple of `pi`, then `(nk p (rho 0), nk p (rho 1), nk p (rho 2))`
  is one of the six rows of Table 2 (`exists_vt`).  Interior: angle sum `2 pi` (rows center, double star, gamma-star, double simple, or, when one tile has `p` in an
  edge interior, simple/star); boundary: `pi` (simple/star).  The paper's "pi-vertex / 2pi-vertex" is the corner-angle sum, which is what `classify` reads.
* `corner_sum`: at a vertex `c` of the target, `sum_k nk (target.pts c) k * mA k = tA c` (no tile has the corner in an edge interior, as `tA c < pi`).
Printed gap: none found in Table 2; the printed statement "any vertex must be ... a pi-, or a 2pi-vertex" tacitly assumes `p` is a vertex of some tile
(otherwise the corner-angle sum is `0`), which is hypothesis `hv` here.
-/

namespace Erdos634.Draft.BeesonZ61

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonZ22

variable {N : ℕ}

/-- The vertex permutation of tile `i` (choice from `tile_sigma`). -/
noncomputable def sig (D : CongruentDissection N) (i : Fin N) : Equiv.Perm (Fin 3) := (tile_sigma D i).choose

theorem sig_angle (D : CongruentDissection N) (i : Fin N) (k : Fin 3) :
    (D.tile i).localAngle ((D.tile i).pts (sig D i k)) = mA D k := (tile_sigma D i).choose_spec.1 k

/-- The corner of kind `k` of tile `i`. -/
noncomputable def cp (D : CongruentDissection N) (i : Fin N) (k : Fin 3) : Plane := (D.tile i).pts (sig D i k)

/-- The number of tiles whose kind-`k` corner is `p`. -/
noncomputable def nk (D : CongruentDissection N) (p : Plane) (k : Fin 3) : ℕ :=
  open Classical in (Finset.univ.filter fun i => cp D i k = p).card

theorem tile_decomp (D : CongruentDissection N) (i : Fin N) (p : Plane) :
    ∃ r : ℝ, (r = 0 ∨ r = Real.pi ∨ r = 2 * Real.pi) ∧
      (D.tile i).localAngle p = ∑ k : Fin 3, (if cp D i k = p then mA D k else 0) + r := by
  classical
  by_cases hp : ∃ j, p = (D.tile i).pts j
  · obtain ⟨j, rfl⟩ := hp
    refine ⟨0, Or.inl rfl, ?_⟩
    have hk : ∀ k : Fin 3, cp D i k = (D.tile i).pts j ↔ k = (sig D i).symm j := by
      intro k
      unfold cp
      rw [(D.tile i).indep.injective.eq_iff, (sig D i).eq_symm_apply]
    rw [Finset.sum_eq_single ((sig D i).symm j)]
    · simp only [hk, if_true, add_zero]
      have := sig_angle D i ((sig D i).symm j)
      rwa [Equiv.apply_symm_apply] at this
    · intro k _ hne; simp [hk, hne]
    · simp
  · have hn : ∀ k, cp D i k ≠ p := fun k h => hp ⟨sig D i k, h.symm⟩
    simp only [hn, if_false, Finset.sum_const_zero, zero_add]
    rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) p with ⟨j, hj, -⟩ | h2 | h1 | h0
    · exact absurd ⟨j, hj⟩ hp
    · exact ⟨_, Or.inr (Or.inr h2), by simp⟩
    · exact ⟨_, Or.inr (Or.inl h1), by simp⟩
    · exact ⟨_, Or.inl h0, by simp [h0]⟩

theorem sum_decomp (D : CongruentDissection N) (p : Plane) :
    ∃ m : ℕ, ∑ i, (D.tile i).localAngle p = ∑ k : Fin 3, (nk D p k : ℝ) * mA D k + m * Real.pi := by
  classical
  choose r hr hd using fun i => tile_decomp D i p
  obtain ⟨x, y, z, hxyz⟩ := Erdos634.PinPlumbing.sum_of_values_real (Finset.univ : Finset (Fin N)) r 0 Real.pi (2 * Real.pi)
    (fun i _ => by rcases hr i with h | h | h <;> simp [h])
  refine ⟨y + 2 * z, ?_⟩
  have h1 : ∑ i, (D.tile i).localAngle p = ∑ i, ∑ k : Fin 3, (if cp D i k = p then mA D k else 0) + ∑ i, r i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hd i
  rw [h1, hxyz, Finset.sum_comm]
  have h2 : ∀ k : Fin 3, ∑ i, (if cp D i k = p then mA D k else 0) = (nk D p k : ℝ) * mA D k := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  simp only [h2]
  push_cast; ring

theorem mA_sum (D : CongruentDissection N) : ∑ k : Fin 3, mA D k = Real.pi := by
  rw [Fin.sum_univ_three]
  exact D.model.angleAt_sum

theorem mA_pos (D : CongruentDissection N) (k : Fin 3) : 0 < mA D k :=
  Erdos634.MarchFlank.cornerAngle_pos D.model k

/-- **Table 2 on a real dissection.** -/
theorem vertex_type (D : CongruentDissection N) (ρ : Equiv.Perm (Fin 3))
    (hγ : mA D (ρ 2) = 2 * Real.pi / 3) (hirr : ∀ r : ℚ, mA D (ρ 0) ≠ (r : ℝ) * Real.pi)
    (p : Plane) (s : ℕ) (hs : s = 1 ∨ s = 2) (hsum : ∑ i, (D.tile i).localAngle p = s * Real.pi)
    (hv : ∃ i j, (D.tile i).pts j = p) :
    ∃ t : VT, nk D p (ρ 0) = t.a ∧ nk D p (ρ 1) = t.b ∧ nk D p (ρ 2) = t.g := by
  obtain ⟨m, hm⟩ := sum_decomp D p
  have hre : ∑ k : Fin 3, (nk D p k : ℝ) * mA D k = (nk D p (ρ 0) : ℝ) * mA D (ρ 0) +
      (nk D p (ρ 1) : ℝ) * mA D (ρ 1) + (nk D p (ρ 2) : ℝ) * mA D (ρ 2) :=
    (Equiv.sum_comp ρ (fun k => (nk D p k : ℝ) * mA D k)).symm.trans (Fin.sum_univ_three _)
  have hpos : 0 < ∑ k : Fin 3, (nk D p k : ℝ) * mA D k := by
    obtain ⟨i, j, hj⟩ := hv
    have hcp : cp D i ((sig D i).symm j) = p := by
      unfold cp; rw [Equiv.apply_symm_apply]; exact hj
    have hnk : 1 ≤ nk D p ((sig D i).symm j) := by
      classical
      unfold nk
      exact Finset.card_pos.mpr ⟨i, by simp [hcp]⟩
    have hle : (nk D p ((sig D i).symm j) : ℝ) * mA D ((sig D i).symm j) ≤ ∑ k : Fin 3, (nk D p k : ℝ) * mA D k :=
      Finset.single_le_sum (f := fun k : Fin 3 => (nk D p k : ℝ) * mA D k)
        (fun k _ => mul_nonneg (Nat.cast_nonneg _) (mA_pos D k).le) (Finset.mem_univ _)
    have h1 : (1 : ℝ) ≤ nk D p ((sig D i).symm j) := by exact_mod_cast hnk
    nlinarith [mA_pos D ((sig D i).symm j)]
  have hpi := Real.pi_pos
  have hmlt : m < s := by
    by_contra hge
    push_neg at hge
    have : (s : ℝ) ≤ m := by exact_mod_cast hge
    nlinarith
  have hq : ((s - m : ℕ) : ℝ) = s - m := by rw [Nat.cast_sub hmlt.le]
  have hsum3 : mA D (ρ 0) + mA D (ρ 1) + mA D (ρ 2) = Real.pi := by
    have := (Equiv.sum_comp ρ (fun k => mA D k)).symm
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [mA_sum D, Fin.sum_univ_three (fun k => mA D k)]
  refine exists_vt (mA D (ρ 0)) (mA D (ρ 1)) (mA D (ρ 2)) hsum3 hγ hirr _ _ _ (s - m) (by omega) ?_
  rw [hq]
  rw [hsum, hre] at hm
  linarith

/-- At a vertex of the target, no tile has the corner in an edge interior, and the corner counts give the target angle. -/
theorem corner_sum (D : CongruentDissection N) (c : Fin 3) :
    ∑ k : Fin 3, (nk D (D.target.pts c) k : ℝ) * mA D k = tA D c := by
  obtain ⟨m, hm⟩ := sum_decomp D (D.target.pts c)
  rw [D.sum_localAngle_eq, D.target.localAngle_vertex c] at hm
  have hlt : tA D c < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.target c
  have hge : 0 ≤ ∑ k : Fin 3, (nk D (D.target.pts c) k : ℝ) * mA D k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (mA_pos D k).le
  have hpi := Real.pi_pos
  have hm0 : m = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have e : cornerAngle (D.target.pts (c + 1)) (D.target.pts c) (D.target.pts (c + 2)) = tA D c := rfl
    nlinarith
  subst hm0
  have e : cornerAngle (D.target.pts (c + 1)) (D.target.pts c) (D.target.pts (c + 2)) = tA D c := rfl
  simp at hm
  linarith

#print axioms vertex_type
#print axioms corner_sum

end Erdos634.Draft.BeesonZ61
