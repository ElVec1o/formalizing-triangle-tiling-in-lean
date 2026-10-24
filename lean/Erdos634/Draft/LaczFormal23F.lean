import Mathlib
import Erdos634.Draft.LaczFormal23E
import Erdos634.MarchFlank
import Erdos634.PinPlumbing

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part F: the vertex data of a rectangle dissection

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), eqs (10)-(12), pp.294-296), Beeson-Zhang.

Let `R` be a `RegionDissection` of `Rect W H` and `lab i : Perm (Fin 3)` a labelling of the corners of tile `i` by the three model angles
`a : Fin 3 -> R` (`angleAt (tile i) k = a (lab i k)`; for a congruent dissection `lab = tauOf`).  For a point `V` let `cnt V l` be the
number of tile corners at `V` with label `l`.  Then:

* `total_cnt`: `sum_V cnt V l = N` for every label `l` (each tile has one corner of each label);
* `vertex_sum_mem`: for a tile vertex `V`, `sum_l cnt V l * a l in {pi/2, pi, 2 pi}` (the printed (10)-(12)), and `V` lies in the rectangle;
* `origin_vertex`: the origin is a tile vertex and `sum_l cnt 0 l * a l = pi/2`.
-/

open MeasureTheory Set Metric Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement

namespace Erdos634.Laczkovich.L23F

open Erdos634.Laczkovich.L1990N (Rect)

variable {N : ℕ}

/-- The set of tile vertices. -/
noncomputable def vtx (R : RegionDissection N) : Finset Plane :=
  Finset.univ.image (fun ik : Fin N × Fin 3 => (R.tile ik.1).pts ik.2)

/-- The number of corners at `V` with label `l`. -/
noncomputable def cnt (R : RegionDissection N) (lab : Fin N → Equiv.Perm (Fin 3)) (V : Plane) (l : Fin 3) : ℕ :=
  (Finset.univ.filter (fun ik : Fin N × Fin 3 => (R.tile ik.1).pts ik.2 = V ∧ lab ik.1 ik.2 = l)).card

theorem total_cnt (R : RegionDissection N) (lab : Fin N → Equiv.Perm (Fin 3)) (l : Fin 3) :
    ∑ V ∈ vtx R, cnt R lab V l = N := by
  set G : Finset (Fin N × Fin 3) := Finset.univ.filter (fun ik => lab ik.1 ik.2 = l) with hG
  have h1 : G.card = ∑ V ∈ vtx R, (G.filter (fun ik => (R.tile ik.1).pts ik.2 = V)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun ik : Fin N × Fin 3 => (R.tile ik.1).pts ik.2)
      (fun ik _ => Finset.mem_image.mpr ⟨ik, Finset.mem_univ _, rfl⟩)
  have h2 : ∀ V, (G.filter (fun ik => (R.tile ik.1).pts ik.2 = V)).card = cnt R lab V l := by
    intro V
    unfold cnt
    rw [hG, Finset.filter_filter]
    congr 1
    ext ik
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h3 : G.card = N := by
    have : G.card = ∑ i : Fin N, (G.filter (fun ik => ik.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun ik : Fin N × Fin 3 => ik.1)
        (fun ik _ => Finset.mem_univ _)
    rw [this]
    have h4 : ∀ i : Fin N, (G.filter (fun ik => ik.1 = i)).card = 1 := by
      intro i
      rw [Finset.card_eq_one]
      refine ⟨(i, (lab i).symm l), ?_⟩
      ext ⟨j, k⟩
      simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨rfl, by rw [← h1]; simp⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by simp, rfl⟩
    simp [h4]
  calc ∑ V ∈ vtx R, cnt R lab V l
      = ∑ V ∈ vtx R, (G.filter (fun ik => (R.tile ik.1).pts ik.2 = V)).card :=
        Finset.sum_congr rfl (fun V _ => (h2 V).symm)
    _ = G.card := h1.symm
    _ = N := h3

variable (R : RegionDissection N) (lab : Fin N → Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ)

/-- The corners at `V`. -/
noncomputable def Fv (V : Plane) : Finset (Fin N × Fin 3) :=
  Finset.univ.filter (fun ik => (R.tile ik.1).pts ik.2 = V)

/-- The tiles having `V` as a vertex. -/
noncomputable def Sv (V : Plane) : Finset (Fin N) :=
  Finset.univ.filter (fun i => ∃ k, (R.tile i).pts k = V)

theorem vertex_sum_cnt (hlab : ∀ i k, angleAt (R.tile i) k = a (lab i k)) (V : Plane) :
    ∑ l, (cnt R lab V l : ℝ) * a l = ∑ ik ∈ Fv R V, angleAt (R.tile ik.1) ik.2 := by
  have h1 : ∑ ik ∈ Fv R V, angleAt (R.tile ik.1) ik.2 = ∑ ik ∈ Fv R V, a (lab ik.1 ik.2) :=
    Finset.sum_congr rfl (fun ik _ => hlab ik.1 ik.2)
  rw [h1, ← Finset.sum_fiberwise (Fv R V) (fun ik => lab ik.1 ik.2) (fun ik => a (lab ik.1 ik.2))]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => a l) (fun ik hik => by
    have := (Finset.mem_filter.mp hik).2
    rw [this])]
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 2
  unfold cnt Fv
  rw [Finset.filter_filter]

/-- Sum of the vertex angles at `V` = sum of the local angles of the tiles having `V` as vertex. -/
theorem vsum_eq (V : Plane) :
    ∑ ik ∈ Fv R V, angleAt (R.tile ik.1) ik.2 = ∑ i ∈ Sv R V, (R.tile i).localAngle V := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Fv R V) (t := Sv R V) (g := fun ik => ik.1) ?_]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2
    have hfib : (Fv R V).filter (fun ik => ik.1 = i) = {(i, k)} := by
      ext ⟨j, m⟩
      simp only [Fv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨rfl, (R.tile j).indep.injective (h1.trans hk.symm)⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hk, rfl⟩
    rw [hfib, Finset.sum_singleton]
    show angleAt (R.tile i) k = _
    rw [← hk, Tri.localAngle_vertex]
    rfl
  · intro ik hik
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ik.2, (Finset.mem_filter.mp hik).2⟩⟩

theorem sum_multiples {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i = 0 ∨ f i = Real.pi ∨ f i = 2 * Real.pi) :
    ∃ j : ℕ, ∑ i ∈ s, f i = j * Real.pi := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s hx ih =>
    obtain ⟨j, hj⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hx, hj]
    rcases h x (Finset.mem_insert_self x s) with h0 | h0 | h0
    · exact ⟨j, by rw [h0]; ring⟩
    · exact ⟨j + 1, by rw [h0]; push_cast; ring⟩
    · exact ⟨j + 2, by rw [h0]; push_cast; ring⟩

theorem finish_arith (S θ : ℝ) (j : ℕ) (hS : 0 < S) (hθ : θ = Real.pi / 2 ∨ θ = Real.pi ∨ θ = 2 * Real.pi)
    (h : S + j * Real.pi = θ) : S = Real.pi / 2 ∨ S = Real.pi ∨ S = 2 * Real.pi := by
  have hpi := Real.pi_pos
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · simp at h; rcases hθ with h' | h' | h' <;> [left; (right; left); (right; right)] <;> linarith
    · simp at h
      rcases hθ with h' | h' | h'
      · exfalso; linarith
      · exfalso; linarith
      · right; left; linarith
  · exfalso
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    rcases hθ with h' | h' | h' <;> nlinarith

/-- A tile containing `p` with local angle at most `pi/2` has `p` as a vertex. -/
theorem vertex_of_small (T : Tri) {p : Plane} (hp : p ∈ T.carrier) (hle : T.localAngle p ≤ Real.pi / 2) :
    ∃ k, T.pts k = p := by
  by_contra hno
  push Not at hno
  have hne := Erdos634.MarchFlank.localAngle_ne_zero_of_mem T hp
  rcases Erdos634.PinPlumbing.localAngle_cases T p with ⟨j, hj, _⟩ | h | h | h
  · exact hno j hj.symm
  · have := Real.pi_pos; linarith
  · have := Real.pi_pos; linarith
  · exact hne h

variable {R lab a}

/-- **The vertex equation** `(10)-(12)`. -/
theorem core_vertex {W H : ℝ} (hW : 0 < W) (hH : 0 < H) (hreg : R.region = Rect W H)
    (hlab : ∀ i k, angleAt (R.tile i) k = a (lab i k)) {V : Plane} (hV : V ∈ Rect W H)
    {θ : ℝ} (hθ : θ = Real.pi / 2 ∨ θ = Real.pi ∨ θ = 2 * Real.pi)
    (hsum : ∑ i, (R.tile i).localAngle V = θ) (hne : (Sv R V).Nonempty) :
    ∑ l, (cnt R lab V l : ℝ) * a l = Real.pi / 2 ∨ ∑ l, (cnt R lab V l : ℝ) * a l = Real.pi ∨
      ∑ l, (cnt R lab V l : ℝ) * a l = 2 * Real.pi := by
  rw [vertex_sum_cnt R lab a hlab, vsum_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun i => ∃ k, (R.tile i).pts k = V) (fun i => (R.tile i).localAngle V)
  rw [hsum] at hsplit
  have hrest : ∃ j : ℕ, ∑ i ∈ Finset.univ.filter (fun i => ¬ ∃ k, (R.tile i).pts k = V),
      (R.tile i).localAngle V = j * Real.pi := by
    apply sum_multiples
    intro i hi
    have hnv : ¬ ∃ k, (R.tile i).pts k = V := (Finset.mem_filter.mp hi).2
    rcases Erdos634.PinPlumbing.localAngle_cases (R.tile i) V with ⟨j, hj, _⟩ | h | h | h
    · exact absurd ⟨j, hj.symm⟩ hnv
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  obtain ⟨j, hj⟩ := hrest
  have hpos : 0 < ∑ i ∈ Sv R V, (R.tile i).localAngle V := by
    apply Finset.sum_pos _ hne
    intro i hi
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2
    rw [← hk, Tri.localAngle_vertex]
    exact Erdos634.MarchFlank.cornerAngle_pos _ _
  refine finish_arith _ θ j hpos hθ ?_
  rw [← hj]
  exact hsplit

theorem pts_mem_rect {W H : ℝ} (hreg : R.region = Rect W H) (i : Fin N) (k : Fin 3) :
    (R.tile i).pts k ∈ Rect W H := by
  rw [← hreg, ← R.covers]
  exact Set.mem_iUnion.mpr ⟨i, subset_convexHull ℝ _ (Set.mem_range_self k)⟩

/-- **Every tile vertex satisfies a vertex equation** (printed (10)-(12) for a rectangle). -/
theorem vertex_sum_mem {W H : ℝ} (hW : 0 < W) (hH : 0 < H) (hreg : R.region = Rect W H)
    (hlab : ∀ i k, angleAt (R.tile i) k = a (lab i k)) {V : Plane} (hV : V ∈ vtx R) :
    ∑ l, (cnt R lab V l : ℝ) * a l = Real.pi / 2 ∨ ∑ l, (cnt R lab V l : ℝ) * a l = Real.pi ∨
      ∑ l, (cnt R lab V l : ℝ) * a l = 2 * Real.pi := by
  obtain ⟨ik, _, rfl⟩ := Finset.mem_image.mp hV
  obtain ⟨θ, hθ, _, hs⟩ := Erdos634.Laczkovich.L23E.sum_localAngle_rect R hW hH hreg _
    (pts_mem_rect hreg ik.1 ik.2)
  exact core_vertex hW hH hreg hlab (pts_mem_rect hreg ik.1 ik.2) hθ hs
    ⟨ik.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ik.2, rfl⟩⟩

/-- **The origin is a tile vertex, with vertex equation `pi/2`.** -/
theorem origin_vertex {W H : ℝ} (hW : 0 < W) (hH : 0 < H) (hreg : R.region = Rect W H)
    (hlab : ∀ i k, angleAt (R.tile i) k = a (lab i k)) :
    (0 : Plane) ∈ vtx R ∧ ∑ l, (cnt R lab 0 l : ℝ) * a l = Real.pi / 2 := by
  have h0 : (0 : Plane) ∈ Rect W H := by simp [Rect]; exact ⟨hW.le, hH.le⟩
  obtain ⟨θ, hθ, hcor, hs⟩ := Erdos634.Laczkovich.L23E.sum_localAngle_rect R hW hH hreg 0 h0
  have hθ' : θ = Real.pi / 2 := hcor (by simp) (by simp)
  have hmem : (0 : Plane) ∈ ⋃ i, (R.tile i).carrier := by rw [R.covers, hreg]; exact h0
  obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp hmem
  have hle : (R.tile i0).localAngle 0 ≤ Real.pi / 2 := by
    rw [← hθ', ← hs]
    exact Finset.single_le_sum (f := fun i => (R.tile i).localAngle 0)
      (fun i _ => (R.tile i).localAngle_nonneg 0) (Finset.mem_univ i0)
  obtain ⟨k0, hk0⟩ := vertex_of_small _ hi0 hle
  have hSv : (Sv R 0).Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k0, hk0⟩⟩
  have hv : (0 : Plane) ∈ vtx R :=
    Finset.mem_image.mpr ⟨(i0, k0), Finset.mem_univ _, hk0⟩
  refine ⟨hv, ?_⟩
  have hcore := core_vertex hW hH hreg hlab h0 hθ (by rw [hθ'] at hs ⊢; exact hs) hSv
    |>.imp_left id
  have hle2 : ∑ l, (cnt R lab 0 l : ℝ) * a l ≤ Real.pi / 2 := by
    rw [vertex_sum_cnt R lab a hlab, vsum_eq, ← hθ', ← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (R.tile i).localAngle_nonneg 0)
  have hpi := Real.pi_pos
  rcases hcore with h | h | h
  · exact h
  · linarith
  · linarith

end Erdos634.Laczkovich.L23F
