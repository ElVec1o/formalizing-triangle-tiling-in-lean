import Mathlib
import Erdos634.Draft.BeesonZ61B

/-!
# Beeson, "Triangle tiling I" (arXiv 1206.2231), Lemma 2 (Euler's equation) on a real `CongruentDissection`

NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.2231, Lemma 2 and its proof); the vertex layer is built on Beeson-Zhang Table 2
(`BeesonZ61B`: `nk`, `cp`, `sum_decomp`, `corner_sum`), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Formalization debt, not progress on the
/goal outcomes.

Printed: "Let a tiling contain Nb boundary vertices, Ns strict interior vertices, and Nn non-strict interior vertices. We then have
N - 1 = Nb + Nn + 2 Ns."  Proof printed: angle sum 2 pi at strict interior vertices, pi at non-strict interior and boundary vertices,
total N pi = pi (corners of ABC) + the rest.

Definitions here (all geometric, following Sect. 2 of the paper): a *vertex* is a point that is a corner of some tile; a *boundary vertex* is a
vertex on the frontier of the target that is not a corner of the target; an interior vertex is *non-strict* when it lies on a tile without being
one of its corners (`OnTileNonVertex`; it is then interior to an edge of that tile), *strict* otherwise.
Result: `euler_equation : N = 1 + Nb + Nn + 2 Ns` (and `N - 1 = ...`), for every `CongruentDissection` (reflections allowed, any N).
Printed gap: none.  The proof tacitly needs (i) the three corners of ABC are tile vertices, (ii) a vertex cannot lie in the interior of a
tile or on two tile edges (here both follow from the angle equation `2 pi = corners + (tiles through p)*pi` with positive corner part).
-/

namespace Erdos634.Draft.BeesonOther1206G

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonZ61
open scoped Classical

variable {N : ℕ}

/-- `p` lies on tile `i` without being one of its corners. -/
def OnTileNonVertex (D : CongruentDissection N) (p : Plane) : Prop :=
  ∃ i, p ∈ (D.tile i).carrier ∧ p ∉ Set.range (D.tile i).pts

/-- The corner-angle sum at `p`. -/
noncomputable def cs (D : CongruentDissection N) (p : Plane) : ℝ :=
  ∑ k : Fin 3, (nk D p k : ℝ) * mA D k

theorem tile_decomp2 (D : CongruentDissection N) (i : Fin N) (p : Plane) :
    ∃ k : ℕ, (D.tile i).localAngle p = ∑ j : Fin 3, (if cp D i j = p then mA D j else 0) + k * Real.pi ∧
      (k = 0 ↔ ¬ (p ∈ (D.tile i).carrier ∧ p ∉ Set.range (D.tile i).pts)) := by
  classical
  by_cases hp : ∃ j, p = (D.tile i).pts j
  · obtain ⟨j, rfl⟩ := hp
    refine ⟨0, ?_, ?_⟩
    · have hk : ∀ k : Fin 3, cp D i k = (D.tile i).pts j ↔ k = (sig D i).symm j := by
        intro k
        unfold cp
        rw [(D.tile i).indep.injective.eq_iff, (sig D i).eq_symm_apply]
      rw [Finset.sum_eq_single ((sig D i).symm j)]
      · simp only [hk, if_true, Nat.cast_zero, zero_mul, add_zero]
        have := sig_angle D i ((sig D i).symm j)
        rwa [Equiv.apply_symm_apply] at this
      · intro k _ hne; simp [hk, hne]
      · simp
    · simp only [true_iff, not_and, not_not]
      intro _; exact ⟨j, rfl⟩
  · have hv' : ∀ k, p ≠ (D.tile i).pts k := fun k h => hp ⟨k, h⟩
    have hn : ∀ k, cp D i k ≠ p := fun k h => hp ⟨sig D i k, h.symm⟩
    have hnr : p ∉ Set.range (D.tile i).pts := fun ⟨j, hj⟩ => hv' j hj.symm
    simp only [hn, if_false, Finset.sum_const_zero, zero_add]
    rcases (D.tile i).classify hv' with hpos | ⟨k0, hk0, hkpos⟩ | ⟨k0, hneg⟩
    · refine ⟨2, ?_, ?_⟩
      · rw [Tri.localAngle, dif_neg hp, if_pos hpos]; push_cast; ring
      · have hc : p ∈ (D.tile i).carrier := by
          rw [(D.tile i).carrier_eq_nonneg_coord]; exact fun j => (hpos j).le
        simp [hc, hnr]
    · refine ⟨1, ?_, ?_⟩
      · have hIn : ¬ ∀ j, 0 < (D.tile i).basis.coord j p := fun hI => absurd hk0 (ne_of_gt (hI k0))
        rw [Tri.localAngle, dif_neg hp, if_neg hIn, if_pos ⟨k0, hk0, hkpos⟩]; push_cast; ring
      · have hc : p ∈ (D.tile i).carrier := by
          rw [(D.tile i).carrier_eq_nonneg_coord]
          intro j
          by_cases hj : j = k0
          · subst hj; exact hk0.ge
          · exact (hkpos j hj).le
        simp [hc, hnr]
    · refine ⟨0, ?_, ?_⟩
      · have hIn : ¬ ∀ j, 0 < (D.tile i).basis.coord j p := fun hI => absurd (hI k0) (not_lt.mpr hneg.le)
        have hE : ¬ ∃ k, (D.tile i).basis.coord k p = 0 ∧ ∀ j, j ≠ k → 0 < (D.tile i).basis.coord j p := by
          rintro ⟨k, hk, hj⟩
          by_cases h : k0 = k
          · subst h; linarith
          · linarith [hj k0 h]
        rw [Tri.localAngle, dif_neg hp, if_neg hIn, if_neg hE]; simp
      · have hc : p ∉ (D.tile i).carrier := by
          rw [(D.tile i).carrier_eq_nonneg_coord]
          intro h
          exact absurd (h k0) (not_le.mpr hneg)
        simp [hc]

theorem sum_decomp2 (D : CongruentDissection N) (p : Plane) :
    ∃ m : ℕ, ∑ i, (D.tile i).localAngle p = cs D p + m * Real.pi ∧ (m = 0 ↔ ¬ OnTileNonVertex D p) := by
  classical
  choose k hk using fun i => tile_decomp2 D i p
  refine ⟨∑ i, k i, ?_, ?_⟩
  · have h1 : ∑ i, (D.tile i).localAngle p =
        ∑ i, ∑ j : Fin 3, (if cp D i j = p then mA D j else 0) + ∑ i, (k i : ℝ) * Real.pi := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (hk i).1
    rw [h1, Finset.sum_comm]
    have h2 : ∀ j : Fin 3, ∑ i, (if cp D i j = p then mA D j else 0) = (nk D p j : ℝ) * mA D j := by
      intro j
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    simp only [h2, cs]
    push_cast
    rw [← Finset.sum_mul]
  · rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h ⟨i, hi⟩
      exact (((hk i).2).mp (h i (Finset.mem_univ _))) hi
    · intro h i _
      refine ((hk i).2).mpr ?_
      intro hi
      exact h ⟨i, hi⟩

theorem cs_pos (D : CongruentDissection N) (p : Plane) (hv : ∃ i j, (D.tile i).pts j = p) : 0 < cs D p := by
  obtain ⟨i, j, hj⟩ := hv
  have hcp : cp D i ((sig D i).symm j) = p := by
    unfold cp; rw [Equiv.apply_symm_apply]; exact hj
  have hnk : 1 ≤ nk D p ((sig D i).symm j) := by
    unfold nk
    exact Finset.card_pos.mpr ⟨i, by simp [hcp]⟩
  have hle : (nk D p ((sig D i).symm j) : ℝ) * mA D ((sig D i).symm j) ≤ cs D p :=
    Finset.single_le_sum (f := fun k : Fin 3 => (nk D p k : ℝ) * mA D k)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (mA_pos D k).le) (Finset.mem_univ _)
  have h1 : (1 : ℝ) ≤ nk D p ((sig D i).symm j) := by exact_mod_cast hnk
  nlinarith [mA_pos D ((sig D i).symm j)]

theorem pts_not_interior (T : Tri) (c : Fin 3) : T.pts c ∉ interior T.carrier := by
  intro h
  have hpos := T.interior_coord_pos h
  have hne : ∀ m : Fin 3, m + 1 ≠ m := by decide
  have h0 : T.basis.coord (c + 1) (T.pts c) = 0 := T.basis.coord_apply_ne (hne c)
  exact absurd h0 (ne_of_gt (hpos (c + 1)))

/-- The three cases of the corner-angle sum at a tile vertex that is not a corner of the target. -/
theorem cs_interior (D : CongruentDissection N) (p : Plane) (hv : ∃ i j, (D.tile i).pts j = p)
    (hp : p ∈ interior D.target.carrier) :
    (¬ OnTileNonVertex D p → cs D p = 2 * Real.pi) ∧ (OnTileNonVertex D p → cs D p = Real.pi) := by
  obtain ⟨m, hm, hm0⟩ := sum_decomp2 D p
  rw [D.sum_localAngle_eq, D.target.localAngle_interior hp] at hm
  have hpos := cs_pos D p hv
  have hpi := Real.pi_pos
  have h3 : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  rcases h3 with h | h | h
  · subst h
    have hn : ¬ OnTileNonVertex D p := hm0.mp rfl
    exact ⟨fun _ => by simp at hm; linarith, fun h' => absurd h' hn⟩
  · subst h
    refine ⟨fun hn => ?_, fun _ => by simp at hm; linarith⟩
    exact absurd (hm0.mpr hn) (by omega)
  · exfalso
    have : (2 : ℝ) ≤ m := by exact_mod_cast h
    nlinarith

theorem cs_frontier (D : CongruentDissection N) (p : Plane) (hv : ∃ i j, (D.tile i).pts j = p)
    (hp : p ∈ frontier D.target.carrier) (hnv : p ∉ Set.range D.target.pts) : cs D p = Real.pi := by
  obtain ⟨m, hm, hm0⟩ := sum_decomp2 D p
  rw [D.sum_localAngle_eq, D.target.localAngle_frontier hp hnv] at hm
  have hpos := cs_pos D p hv
  have hpi := Real.pi_pos
  have h3 : m = 0 ∨ 1 ≤ m := by omega
  rcases h3 with h | h
  · subst h; simp at hm; linarith
  · exfalso
    have : (1 : ℝ) ≤ m := by exact_mod_cast h
    nlinarith


/-- The set of tile vertices (corners of some tile). -/
noncomputable def VS (D : CongruentDissection N) : Finset Plane :=
  Finset.univ.image (fun x : Fin N × Fin 3 => (D.tile x.1).pts x.2)

theorem mem_VS (D : CongruentDissection N) (p : Plane) : p ∈ VS D ↔ ∃ i j, (D.tile i).pts j = p := by
  unfold VS
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

/-- Boundary vertices: tile vertices on the frontier of the target that are not corners of the target. -/
noncomputable def Nb (D : CongruentDissection N) : ℕ :=
  ((VS D).filter fun p => p ∈ frontier D.target.carrier ∧ p ∉ Set.range D.target.pts).card

/-- Strict interior vertices. -/
noncomputable def Ns (D : CongruentDissection N) : ℕ :=
  ((VS D).filter fun p => p ∈ interior D.target.carrier ∧ ¬ OnTileNonVertex D p).card

/-- Non-strict interior vertices. -/
noncomputable def Nn (D : CongruentDissection N) : ℕ :=
  ((VS D).filter fun p => p ∈ interior D.target.carrier ∧ OnTileNonVertex D p).card

theorem VS_sub (D : CongruentDissection N) (p : Plane) (hp : p ∈ VS D) : p ∈ D.target.carrier := by
  obtain ⟨i, j, rfl⟩ := (mem_VS D p).mp hp
  rw [← D.covers]
  exact Set.mem_iUnion.mpr ⟨i, subset_convexHull ℝ _ ⟨j, rfl⟩⟩

theorem cp_mem_VS (D : CongruentDissection N) (i : Fin N) (k : Fin 3) : cp D i k ∈ VS D :=
  (mem_VS D _).mpr ⟨i, sig D i k, rfl⟩

theorem sum_cs (D : CongruentDissection N) : ∑ p ∈ VS D, cs D p = N * Real.pi := by
  have h1 : ∀ k : Fin 3, ∑ p ∈ VS D, (nk D p k : ℝ) = N := by
    intro k
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N))) (t := VS D)
      (f := fun i => cp D i k) (fun i _ => cp_mem_VS D i k)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    unfold nk
    rw [← Nat.cast_sum, ← this]
  unfold cs
  rw [Finset.sum_comm]
  have : ∀ k : Fin 3, ∑ p ∈ VS D, (nk D p k : ℝ) * mA D k = N * mA D k := by
    intro k; rw [← Finset.sum_mul, h1]
  simp only [this]
  rw [← Finset.mul_sum, BeesonZ61.mA_sum]

theorem corner_mem_VS (D : CongruentDissection N) (c : Fin 3) : D.target.pts c ∈ VS D := by
  have hc := corner_sum D c
  have hpos : 0 < tA D c := Erdos634.MarchFlank.cornerAngle_pos D.target c
  have : ∃ k, nk D (D.target.pts c) k ≠ 0 := by
    by_contra h
    push_neg at h
    simp [h] at hc
    linarith
  obtain ⟨k, hk⟩ := this
  unfold nk at hk
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hk)
  have hi' : cp D i k = D.target.pts c := (Finset.mem_filter.mp hi).2
  rw [← hi']
  exact cp_mem_VS D i k

theorem sum_cs_corners (D : CongruentDissection N) :
    ∑ p ∈ (VS D).filter (fun p => p ∈ Set.range D.target.pts), cs D p = Real.pi := by
  have hF : (VS D).filter (fun p => p ∈ Set.range D.target.pts) = Finset.univ.image D.target.pts := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · exact fun h => h.2
    · rintro ⟨c, rfl⟩; exact ⟨corner_mem_VS D c, c, rfl⟩
  rw [hF, Finset.sum_image (fun a _ b _ h => D.target.indep.injective h)]
  have : ∀ c : Fin 3, cs D (D.target.pts c) = tA D c := fun c => corner_sum D c
  simp only [this]
  rw [Fin.sum_univ_three]
  exact D.target.angleAt_sum

/-- **Pointwise split of the corner sum over the four kinds of vertex.** -/
theorem cs_split (D : CongruentDissection N) (p : Plane) (hp : p ∈ VS D) :
    cs D p = (if p ∈ Set.range D.target.pts then cs D p else 0)
      + (if p ∈ frontier D.target.carrier ∧ p ∉ Set.range D.target.pts then Real.pi else 0)
      + (if p ∈ interior D.target.carrier ∧ OnTileNonVertex D p then Real.pi else 0)
      + (if p ∈ interior D.target.carrier ∧ ¬ OnTileNonVertex D p then 2 * Real.pi else 0) := by
  have hv := (mem_VS D p).mp hp
  have hcar := VS_sub D p hp
  by_cases hc : p ∈ Set.range D.target.pts
  · have hni : p ∉ interior D.target.carrier := by
      obtain ⟨c, rfl⟩ := hc; exact pts_not_interior _ c
    simp [hc, hni]
  · by_cases hi : p ∈ interior D.target.carrier
    · have hnf : p ∉ frontier D.target.carrier := fun h => h.2 hi
      obtain ⟨h1, h2⟩ := cs_interior D p hv hi
      by_cases hn : OnTileNonVertex D p
      · simp [hc, hi, hn, hnf, h2 hn]
      · simp [hc, hi, hn, hnf, h1 hn]
    · have hf : p ∈ frontier D.target.carrier := by
        refine ⟨?_, hi⟩
        rw [D.target.isCompact.isClosed.closure_eq]; exact hcar
      simp [hc, hi, hf, cs_frontier D p hv hf hc]

/-- **Lemma 2 (Euler's equation)** of Beeson, "Triangle tiling I" (arXiv 1206.2231), for every `CongruentDissection`:
`N = 1 + Nb + Nn + 2 Ns`. -/
theorem euler_equation (D : CongruentDissection N) : N = 1 + Nb D + Nn D + 2 * Ns D := by
  have hpi := Real.pi_pos
  have h := sum_cs D
  rw [Finset.sum_congr rfl (fun p hp => cs_split D p hp)] at h
  simp only [Finset.sum_add_distrib] at h
  have e1 : ∑ p ∈ VS D, (if p ∈ frontier D.target.carrier ∧ p ∉ Set.range D.target.pts then Real.pi else 0)
      = (Nb D : ℝ) * Real.pi := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have e2 : ∑ p ∈ VS D, (if p ∈ interior D.target.carrier ∧ OnTileNonVertex D p then Real.pi else 0)
      = (Nn D : ℝ) * Real.pi := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have e3 : ∑ p ∈ VS D, (if p ∈ interior D.target.carrier ∧ ¬ OnTileNonVertex D p then 2 * Real.pi else 0)
      = (Ns D : ℝ) * (2 * Real.pi) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have e0 : ∑ p ∈ VS D, (if p ∈ Set.range D.target.pts then cs D p else 0) = Real.pi := by
    rw [← Finset.sum_filter]; exact sum_cs_corners D
  rw [e0, e1, e2, e3] at h
  have h' : (N : ℝ) = 1 + Nb D + Nn D + 2 * Ns D := by
    have : ((N : ℝ) - (1 + Nb D + Nn D + 2 * Ns D)) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hpi.ne'
  exact_mod_cast h'

/-- The statement as printed: `N - 1 = Nb + Nn + 2 Ns`. -/
theorem euler_equation_printed (D : CongruentDissection N) : N - 1 = Nb D + Nn D + 2 * Ns D := by
  have := euler_equation D; omega

#print axioms euler_equation
#print axioms euler_equation_printed

end Erdos634.Draft.BeesonOther1206G
