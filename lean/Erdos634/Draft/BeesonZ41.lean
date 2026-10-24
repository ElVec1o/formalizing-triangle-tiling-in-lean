import Mathlib
import Erdos634.Draft.BeesonMap18b

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemma 4.1 (perfect pairing of c-internal tiles) and Lemma 4.2 (angles `j pi/3 + k alpha`)

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Sect. 4.1-4.2, Lemmas 4.1, 4.2), Beeson-Rosu, Laczkovich (DCG 48 (2012)),
Paliy, Zhang.  Formalization debt, not progress on the /goal outcomes.

Lemma 4.1 is formalized in its printed proof's own two steps, with the tiling data abstracted to a finite family of "supported tiles":
* `c_count_eq` (the counting step): if `a/b` is rational and `c/a` is irrational, two nonnegative integer combinations
  `x a + y b + z c` and `x' a + y' b + z' c` that are equal (the length of one segment, counted on its two sides) have `z = z'`.
* `c_pairing` (the pairing step): for a finite family `U` of tiles supported on segments (`seg`), on one of two sides (`side`), with
  edge kind `kind u in {a,b,c}` and edge length `len`, if on every segment the two sides have equal total length (both equal `|seg|`),
  the `c`-tiles admit a fixed-point-free involution `sigma` preserving the segment and switching the side.
* `lemma41` combines them.
NOT here (named blocker): that the tiles of a `CongruentDissection` supported on a maximal segment form such a family with
`sum len = |segment|` on each side (the segment/"supported tile" layer; cf. `LinkC`/`Supp` in `Draft/Beeson*`), and that
a c-internal tile's c-edge lies in exactly one maximal segment.

Lemma 4.2: `Reach` is the set of angles obtained from `0` by rotating (either way) by `alpha`, `beta = pi/3 - alpha`, `gamma = 2 pi/3`
and `pi` (the printed proof's generating moves).  `reach_inA`: `Reach subset A`; `reach_unique`: for `alpha` not a rational multiple of `pi`
each `theta in Reach` is `j pi/3 + k alpha` mod `2 pi` with `j in Fin 6`, `k in Z` UNIQUE.
NOT here: that the direction of every tiling segment lies in `Reach` (induction along tile adjacency from a segment on the x-axis).
-/

namespace Erdos634.Draft.BeesonZ41

open Erdos634.Draft.BeesonMap18b

/-! ## Lemma 4.1, counting step -/

theorem c_count_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : ∃ q : ℚ, a / b = q)
    (hc : ¬ ∃ q : ℚ, c / a = q) {x y z x' y' z' : ℕ}
    (h : (x : ℝ) * a + y * b + z * c = x' * a + y' * b + z' * c) : z = z' := by
  by_contra hne
  apply hc
  obtain ⟨q, hq⟩ := hab
  have hq0 : (q : ℝ) ≠ 0 := by
    intro h0; rw [h0] at hq; exact (div_pos ha hb).ne' hq
  have hbq : b = a / q := by
    field_simp at hq ⊢; linarith
  have hz : ((z : ℚ) - z') ≠ 0 := by
    intro h0; exact hne (by exact_mod_cast sub_eq_zero.mp h0)
  have hz' : ((z : ℝ) - z') ≠ 0 := by exact_mod_cast hz
  refine ⟨(((x' : ℚ) - x) + ((y' : ℚ) - y) / q) / ((z : ℚ) - z'), ?_⟩
  push_cast
  rw [hbq] at h
  field_simp
  field_simp at h
  nlinarith [h]

/-! ## Lemma 4.1, pairing step -/

section Pairing
variable {U S : Type*} [Fintype U] [DecidableEq U]

open Classical in
theorem c_pairing (seg : U → S) (side : U → Bool) (kind : U → Fin 3) (len : U → ℝ) (a b c : ℝ)
    (hlen : ∀ u, len u = ![a, b, c] (kind u))
    (hsum : ∀ s, ∑ u ∈ Finset.univ.filter (fun u => seg u = s ∧ side u = true), len u
        = ∑ u ∈ Finset.univ.filter (fun u => seg u = s ∧ side u = false), len u)
    (hcount : ∀ s, (∑ u ∈ Finset.univ.filter (fun u => seg u = s ∧ side u = true), len u
        = ∑ u ∈ Finset.univ.filter (fun u => seg u = s ∧ side u = false), len u) →
      (Finset.univ.filter (fun u => seg u = s ∧ side u = true ∧ kind u = 2)).card
        = (Finset.univ.filter (fun u => seg u = s ∧ side u = false ∧ kind u = 2)).card) :
    ∃ σ : U → U, ∀ u, kind u = 2 → kind (σ u) = 2 ∧ σ (σ u) = u ∧ seg (σ u) = seg u ∧ side (σ u) ≠ side u := by
  -- per-segment equivalence of the c-tiles of the two sides
  have e : ∀ s : S, {u : U // seg u = s ∧ side u = true ∧ kind u = 2} ≃ {u : U // seg u = s ∧ side u = false ∧ kind u = 2} := by
    intro s
    apply Fintype.equivOfCardEq
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hcount s (hsum s)
  let g : S → U → U := fun s u =>
    if h : seg u = s ∧ side u = true ∧ kind u = 2 then (e s ⟨u, h⟩).1 else u
  let k : S → U → U := fun s u =>
    if h : seg u = s ∧ side u = false ∧ kind u = 2 then ((e s).symm ⟨u, h⟩).1 else u
  have hg : ∀ s u, (seg u = s ∧ side u = true ∧ kind u = 2) →
      (seg (g s u) = s ∧ side (g s u) = false ∧ kind (g s u) = 2) ∧ k s (g s u) = u := by
    intro s u h
    have h1 : g s u = (e s ⟨u, h⟩).1 := by simp only [g, dif_pos h]
    have h2 := (e s ⟨u, h⟩).2
    rw [← h1] at h2
    refine ⟨h2, ?_⟩
    have : k s (g s u) = ((e s).symm ⟨g s u, h2⟩).1 := by simp only [k, dif_pos h2]
    rw [this]
    have h3 : (⟨g s u, h2⟩ : {w : U // seg w = s ∧ side w = false ∧ kind w = 2}) = e s ⟨u, h⟩ :=
      Subtype.ext h1
    rw [h3]; simp
  have hk : ∀ s u, (seg u = s ∧ side u = false ∧ kind u = 2) →
      (seg (k s u) = s ∧ side (k s u) = true ∧ kind (k s u) = 2) ∧ g s (k s u) = u := by
    intro s u h
    have h1 : k s u = ((e s).symm ⟨u, h⟩).1 := by simp only [k, dif_pos h]
    have h2 := ((e s).symm ⟨u, h⟩).2
    rw [← h1] at h2
    refine ⟨h2, ?_⟩
    have : g s (k s u) = (e s ⟨k s u, h2⟩).1 := by simp only [g, dif_pos h2]
    rw [this]
    have h3 : (⟨k s u, h2⟩ : {w : U // seg w = s ∧ side w = true ∧ kind w = 2}) = (e s).symm ⟨u, h⟩ :=
      Subtype.ext h1
    rw [h3]; simp
  refine ⟨fun u => if side u = true then g (seg u) u else k (seg u) u, ?_⟩
  intro u hu
  by_cases hs : side u = true
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hg (seg u) u ⟨rfl, hs, hu⟩
    simp [hs, h1, h2, h3, h4]
  · have hs' : side u = false := by simpa using hs
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hk (seg u) u ⟨rfl, hs', hu⟩
    simp [hs, hs', h1, h2, h3, h4]


/-- sum of lengths by kind. -/
theorem sum_by_kind (kind : U → Fin 3) (len : U → ℝ) (a b c : ℝ)
    (hlen : ∀ u, len u = ![a, b, c] (kind u)) (F : Finset U) :
    ∑ u ∈ F, len u = (F.filter (fun u => kind u = 0)).card * a + (F.filter (fun u => kind u = 1)).card * b
      + (F.filter (fun u => kind u = 2)).card * c := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := (Finset.univ : Finset (Fin 3))) (g := kind)
    (fun _ _ => Finset.mem_univ _), Fin.sum_univ_three]
  have : ∀ i : Fin 3, ∑ u ∈ F.filter (fun u => kind u = i), len u = (F.filter (fun u => kind u = i)).card * ![a, b, c] i := by
    intro i
    rw [Finset.sum_congr rfl (g := fun _ => ![a, b, c] i) (fun u hu => by rw [hlen u, (Finset.mem_filter.mp hu).2])]
    simp
  rw [this, this, this]; simp

open Classical in
/-- **Lemma 4.1** (Beeson-Zhang): with `a/b` rational, `c/a` irrational and equal side-lengths on every segment, the c-tiles pair up. -/
theorem lemma41 (seg : U → S) (side : U → Bool) (kind : U → Fin 3) (len : U → ℝ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : ∃ q : ℚ, a / b = q) (hc : ¬ ∃ q : ℚ, c / a = q)
    (hlen : ∀ u, len u = ![a, b, c] (kind u))
    (hsum : ∀ s, ∑ u ∈ Finset.univ.filter (fun u => seg u = s ∧ side u = true), len u
        = ∑ u ∈ Finset.univ.filter (fun u => seg u = s ∧ side u = false), len u) :
    ∃ σ : U → U, ∀ u, kind u = 2 → kind (σ u) = 2 ∧ σ (σ u) = u ∧ seg (σ u) = seg u ∧ side (σ u) ≠ side u := by
  refine c_pairing seg side kind len a b c hlen hsum ?_
  intro s hs
  rw [sum_by_kind kind len a b c hlen, sum_by_kind kind len a b c hlen] at hs
  have := c_count_eq ha hb hab hc hs
  simpa [Finset.filter_filter, and_assoc] using this

/-- witness: two c-tiles on one segment, one on each side (`a = b = 1`, `c = sqrt 2`). -/
theorem wit41 : ∃ σ : Fin 2 → Fin 2, ∀ u, (fun _ : Fin 2 => (2 : Fin 3)) u = 2 →
    (fun _ : Fin 2 => (2 : Fin 3)) (σ u) = 2 ∧ σ (σ u) = u ∧ (fun _ : Fin 2 => ()) (σ u) = (fun _ : Fin 2 => ()) u ∧
      (fun i : Fin 2 => decide (i = 0)) (σ u) ≠ (fun i : Fin 2 => decide (i = 0)) u := by
  refine lemma41 (fun _ : Fin 2 => ()) (fun i : Fin 2 => decide (i = 0)) (fun _ => (2 : Fin 3))
    (fun _ => Real.sqrt 2) (a := 1) (b := 1) (c := Real.sqrt 2) one_pos one_pos ⟨1, by norm_num⟩ ?_ ?_ ?_
  · rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by rw [← hq]; simp⟩
  · intro u; simp
  · intro s
    simp only [Finset.sum_const, nsmul_eq_mul]
    congr 1

end Pairing

/-! ## Lemma 4.2 -/

/-- angles reachable from the x-axis by rotating by `alpha`, `beta = pi/3 - alpha`, `gamma = 2 pi/3`, `pi`, in either sense. -/
inductive Reach (α : ℝ) : ℝ → Prop
  | zero : Reach α 0
  | addA {θ} : Reach α θ → Reach α (θ + α)
  | subA {θ} : Reach α θ → Reach α (θ - α)
  | addB {θ} : Reach α θ → Reach α (θ + (Real.pi / 3 - α))
  | subB {θ} : Reach α θ → Reach α (θ - (Real.pi / 3 - α))
  | addG {θ} : Reach α θ → Reach α (θ + 2 * Real.pi / 3)
  | subG {θ} : Reach α θ → Reach α (θ - 2 * Real.pi / 3)
  | addP {θ} : Reach α θ → Reach α (θ + Real.pi)
  | subP {θ} : Reach α θ → Reach α (θ - Real.pi)

theorem reach_inA {α θ : ℝ} (h : Reach α θ) : InA α θ := by
  induction h with
  | zero => exact ⟨0, 0, by simp⟩
  | addA _ ih => obtain ⟨j, k, rfl⟩ := ih; exact ⟨j, k + 1, by push_cast; ring⟩
  | subA _ ih => obtain ⟨j, k, rfl⟩ := ih; exact ⟨j, k - 1, by push_cast; ring⟩
  | addB _ ih => obtain ⟨j, k, rfl⟩ := ih; exact ⟨j + 1, k - 1, by push_cast; ring⟩
  | subB _ ih => obtain ⟨j, k, rfl⟩ := ih; exact ⟨j - 1, k + 1, by push_cast; ring⟩
  | addG _ ih => obtain ⟨j, k, rfl⟩ := ih; exact ⟨j + 2, k, by push_cast; ring⟩
  | subG _ ih => obtain ⟨j, k, rfl⟩ := ih; exact ⟨j - 2, k, by push_cast; ring⟩
  | addP _ ih => obtain ⟨j, k, rfl⟩ := ih; exact ⟨j + 3, k, by push_cast; ring⟩
  | subP _ ih => obtain ⟨j, k, rfl⟩ := ih; exact ⟨j - 3, k, by push_cast; ring⟩

/-- **Lemma 4.2** (Beeson-Zhang): for `alpha` not a rational multiple of `pi`, every reachable angle is
`j pi/3 + k alpha` modulo `2 pi`, with `j in {0..5}` and `k in Z` unique. -/
theorem reach_unique {α θ : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (h : Reach α θ) :
    ∃! p : Fin 6 × ℤ, ∃ m : ℤ, θ = ((p.1 : ℕ) : ℝ) * (Real.pi / 3) + (p.2 : ℝ) * α + 2 * Real.pi * m := by
  obtain ⟨j, k, rfl⟩ := reach_inA h
  have hr0 : 0 ≤ j % 6 := Int.emod_nonneg _ (by norm_num)
  have hr : (((j % 6).toNat : ℕ) : ℤ) = j % 6 := Int.toNat_of_nonneg hr0
  have hlt : (j % 6).toNat < 6 := by omega
  have hj : j = (((j % 6).toNat : ℕ) : ℤ) + 6 * (j / 6) := by omega
  refine ⟨(⟨(j % 6).toNat, hlt⟩, k), ⟨j / 6, ?_⟩, ?_⟩
  · have : (j : ℝ) = (((j % 6).toNat : ℕ) : ℝ) + 6 * ((j / 6 : ℤ) : ℝ) := by exact_mod_cast hj
    simp only
    rw [this]; ring
  · rintro ⟨r, k'⟩ ⟨m, hm⟩
    have e : (((r : ℕ) : ℤ) + 6 * m : ℤ) * (Real.pi / 3) + (k' : ℝ) * α = (j : ℝ) * (Real.pi / 3) + (k : ℝ) * α := by
      push_cast; rw [hm]; ring
    obtain ⟨h1, h2⟩ := repr_unique hα e
    have hr6 : (r : ℕ) < 6 := r.2
    have hrr : (r : ℕ) = (j % 6).toNat := by omega
    exact Prod.ext (Fin.ext hrr) h2

/-- witness for the hypotheses (`alpha = 1`): `pi/3 + 1` is reachable, and its representation exists. -/
theorem wit42 : (¬ ∃ q : ℚ, (1 : ℝ) = (q : ℝ) * Real.pi) ∧ Reach 1 (Real.pi / 3 + 1) ∧
    ∃ p : Fin 6 × ℤ, ∃ m : ℤ, Real.pi / 3 + 1 = ((p.1 : ℕ) : ℝ) * (Real.pi / 3) + (p.2 : ℝ) * 1 + 2 * Real.pi * m := by
  have hα := (Erdos634.BeesonCol6.phi_wit).1
  have hR : Reach 1 (Real.pi / 3 + 1) := by
    have h := Reach.addA (Reach.addA (Reach.addB (Reach.zero (α := 1))))
    convert h using 1; ring
  exact ⟨hα, hR, (reach_unique hα hR).exists⟩

#print axioms c_count_eq
#print axioms c_pairing
#print axioms lemma41
#print axioms wit41
#print axioms reach_unique
#print axioms wit42
end Erdos634.Draft.BeesonZ41
