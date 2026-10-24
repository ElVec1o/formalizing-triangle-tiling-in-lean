import Mathlib
import Erdos634.Draft.LaczFormal1990M
import Erdos634.RegionDissection

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4 walk), part N: the division of a rectangle side into tile edges

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
For a region dissection of `Rect W H` (`0 <= W, H`): `contact_cases` (a tile point on `y=0` is a vertex or in a base edge),
`base_eq` (tile edges on `y=0` with overlapping open intervals coincide), `exists_cover`, and `exists_chain`: there is a
chain `0 = x_0 < ... < x_n = W` of tile edges lying on the bottom side, consecutive (`Chain`), with `sum_width`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990M Erdos634.RegionDissection

namespace Erdos634.Laczkovich.L1990N

noncomputable def pr1 : Plane →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap

@[simp] theorem pr1_apply (z : Plane) : pr1 z = z 1 := rfl

theorem pr1_ne : pr1 ≠ 0 := by
  intro h
  have := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (EuclideanSpace.single 1 (1:ℝ))) h
  simp at this

theorem sum_shift {M : Type*} [AddCommMonoid M] (g : Fin 3 → M) (m : Fin 3) :
    ∑ l, g l = g m + g (m + 1) + g (m + 2) := by
  fin_cases m <;> simp [Fin.sum_univ_three] <;> abel

theorem exists_pos_height {T : Tri} (hy : ∀ l, 0 ≤ T.pts l 1) : ∃ m, 0 < T.pts m 1 := by
  by_contra h
  push Not at h
  have h0 : ∀ l, pr1 (T.pts l) = 0 := fun l => le_antisymm (h l) (hy l)
  exact two_vertices_on_line T pr1 0 pr1_ne h0

theorem fin3_distinct (m : Fin 3) : m ≠ m + 1 ∧ m ≠ m + 2 ∧ m + 1 ≠ m + 2 := by
  fin_cases m <;> decide

/-- A point of a tile lying on the line `y = 0` of a tile contained in `y ≥ 0` is a vertex on the line or lies in a
base edge. -/
theorem contact_cases {T : Tri} (hy : ∀ l, 0 ≤ T.pts l 1) {z : Plane} (hz : z ∈ T.carrier) (hz1 : z 1 = 0) :
    (∃ l, z = T.pts l) ∨
    (∃ a b k : Fin 3, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ T.pts a 1 = 0 ∧ T.pts b 1 = 0 ∧ T.pts a 0 < T.pts b 0 ∧
      T.pts a 0 ≤ z 0 ∧ z 0 ≤ T.pts b 0) := by
  obtain ⟨m, hm⟩ := exists_pos_height hy
  have hc : ∀ i, 0 ≤ T.basis.coord i z := by
    have := hz; rw [T.carrier_eq_nonneg_coord] at this; exact this
  have hs : ∑ i, T.basis.coord i z = 1 := T.basis.sum_coord_apply_eq_one z
  have hv : ∑ i, T.basis.coord i z • T.pts i = z := T.basis.linear_combination_coord_eq_self z
  rw [sum_shift _ m] at hs hv
  set cm := T.basis.coord m z
  set c1 := T.basis.coord (m + 1) z
  set c2 := T.basis.coord (m + 2) z
  have e1 : z 1 = cm * T.pts m 1 + c1 * T.pts (m + 1) 1 + c2 * T.pts (m + 2) 1 := by
    rw [← hv, comb3_apply]
  have e0 : z 0 = cm * T.pts m 0 + c1 * T.pts (m + 1) 0 + c2 * T.pts (m + 2) 0 := by
    rw [← hv, comb3_apply]
  have hcm : 0 ≤ cm := hc m
  have hc1 : 0 ≤ c1 := hc _
  have hc2 : 0 ≤ c2 := hc _
  have y1 := hy (m + 1)
  have y2 := hy (m + 2)
  have hcm0 : cm = 0 := by
    have : cm * T.pts m 1 = 0 := by nlinarith [mul_nonneg hc1 y1, mul_nonneg hc2 y2, mul_nonneg hcm hm.le]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  obtain ⟨d1, d2, d3⟩ := fin3_distinct m
  rcases hc1.eq_or_lt with h1 | h1
  · left
    refine ⟨m + 2, ?_⟩
    rw [← hv, ← h1, hcm0]; have : c2 = 1 := by linarith
    rw [this]; simp
  rcases hc2.eq_or_lt with h2 | h2
  · left
    refine ⟨m + 1, ?_⟩
    rw [← hv, ← h2, hcm0]; have : c1 = 1 := by linarith
    rw [this]; simp
  right
  have hy1 : T.pts (m + 1) 1 = 0 := by
    have : c1 * T.pts (m + 1) 1 = 0 := by nlinarith [mul_nonneg hc1 y1, mul_nonneg hc2 y2]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hy2 : T.pts (m + 2) 1 = 0 := by
    have : c2 * T.pts (m + 2) 1 = 0 := by nlinarith [mul_nonneg hc1 y1, mul_nonneg hc2 y2]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hne : T.pts (m + 1) 0 ≠ T.pts (m + 2) 0 := by
    intro h
    apply d3
    apply T.indep.injective
    ext l; fin_cases l
    · simpa using h
    · simp [hy1, hy2]
  have hc1' : c1 = 1 - c2 := by linarith
  have hz0 : z 0 = T.pts (m + 1) 0 + c2 * (T.pts (m + 2) 0 - T.pts (m + 1) 0) := by
    rw [e0, hcm0, hc1']; ring
  have hc1'' : 0 ≤ 1 - c2 := by linarith
  rcases lt_or_gt_of_ne hne with hl | hl
  · refine ⟨m + 1, m + 2, m, d3, d1.symm, d2.symm, hy1, hy2, hl, ?_, ?_⟩
    · rw [hz0]; nlinarith [mul_nonneg hc2 (sub_nonneg.mpr hl.le)]
    · rw [hz0]; nlinarith [mul_nonneg hc1'' (sub_nonneg.mpr hl.le)]
  · refine ⟨m + 2, m + 1, m, d3.symm, d2.symm, d1.symm, hy2, hy1, hl, ?_, ?_⟩
    · rw [hz0]; nlinarith [mul_nonneg hc1'' (sub_nonneg.mpr hl.le)]
    · rw [hz0]; nlinarith [mul_nonneg hc2 (sub_nonneg.mpr hl.le)]


/-! ## Dissections of a rectangle -/

def Rect (W H : ℝ) : Set Plane := {z | 0 ≤ z 0 ∧ z 0 ≤ W ∧ 0 ≤ z 1 ∧ z 1 ≤ H}

/-- A tile edge on the line `y = 0`: tile `i`, base vertices `a` (left) and `b` (right), apex `k`. -/
structure BE (N : ℕ) where
  i : Fin N
  a : Fin 3
  b : Fin 3
  k : Fin 3

variable {N : ℕ}

def BE.xa (R : RegionDissection N) (e : BE N) : ℝ := (R.tile e.i).pts e.a 0
def BE.xb (R : RegionDissection N) (e : BE N) : ℝ := (R.tile e.i).pts e.b 0

def BE.Ok (R : RegionDissection N) (e : BE N) : Prop :=
  e.a ≠ e.b ∧ e.a ≠ e.k ∧ e.b ≠ e.k ∧ (R.tile e.i).pts e.a 1 = 0 ∧ (R.tile e.i).pts e.b 1 = 0 ∧
    e.xa R < e.xb R

variable {R : RegionDissection N} {W H : ℝ}

theorem vertex_mem_rect (hreg : R.region = Rect W H) (i : Fin N) (l : Fin 3) :
    (R.tile i).pts l 0 ∈ Set.Icc 0 W ∧ (R.tile i).pts l 1 ∈ Set.Icc 0 H := by
  have h1 : (R.tile i).pts l ∈ R.region := by
    rw [← R.covers]
    exact Set.mem_iUnion.mpr ⟨i, subset_convexHull ℝ _ ⟨l, rfl⟩⟩
  rw [hreg] at h1
  obtain ⟨a, b, c, d⟩ := h1
  exact ⟨⟨a, b⟩, ⟨c, d⟩⟩

theorem tile_y_nonneg (hreg : R.region = Rect W H) (i : Fin N) (l : Fin 3) : 0 ≤ (R.tile i).pts l 1 :=
  (vertex_mem_rect hreg i l).2.1

theorem apex_pos (hreg : R.region = Rect W H) {e : BE N} (he : e.Ok R) : 0 < (R.tile e.i).pts e.k 1 := by
  obtain ⟨hab, hak, hbk, ha, hb, _⟩ := he
  rcases (tile_y_nonneg hreg e.i e.k).eq_or_lt with h | h
  · exfalso
    refine two_vertices_on_line (R.tile e.i) pr1 0 pr1_ne (fun l => ?_)
    have : ∀ l : Fin 3, l = e.a ∨ l = e.b ∨ l = e.k := by
      revert hab hak hbk; generalize e.a = a; generalize e.b = b; generalize e.k = k
      revert a b k; decide
    rcases this l with rfl | rfl | rfl
    · simpa using ha
    · simpa using hb
    · simpa using h.symm
  · exact h

theorem fin3_same_tile : ∀ a b k a' b' k' : Fin 3, a ≠ b → a ≠ k → b ≠ k → a' ≠ b' → a' ≠ k' → b' ≠ k' →
    a' ≠ k → b' ≠ k → k' ≠ a → k' ≠ b → (a = a' ∧ b = b' ∧ k = k') ∨ (a = b' ∧ b = a' ∧ k = k') := by
  decide

/-- Two tile edges on `y=0` whose open intervals overlap are the same edge. -/
theorem base_eq (hreg : R.region = Rect W H) {e e' : BE N} (he : e.Ok R) (he' : e'.Ok R)
    (hov : max (e.xa R) (e'.xa R) < min (e.xb R) (e'.xb R)) : e = e' := by
  by_cases hi : e.i = e'.i
  · obtain ⟨i, a, b, k⟩ := e
    obtain ⟨i', a', b', k'⟩ := e'
    simp only at hi; subst hi
    have hk := apex_pos hreg he
    have hk' := apex_pos hreg he'
    obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := he
    obtain ⟨hab', hak', hbk', ha', hb', hlt'⟩ := he'
    simp only at *
    have h1 : a' ≠ k := fun h => by rw [h] at ha'; linarith
    have h2 : b' ≠ k := fun h => by rw [h] at hb'; linarith
    have h3 : k' ≠ a := fun h => by rw [← h] at ha; linarith
    have h4 : k' ≠ b := fun h => by rw [← h] at hb; linarith
    rcases fin3_same_tile a b k a' b' k' hab hak hbk hab' hak' hbk' h1 h2 h3 h4 with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
    · subst r1; subst r2; subst r3; rfl
    · exfalso; subst r1; subst r2
      simp only [BE.xa, BE.xb] at hlt hlt'; linarith
  · exfalso
    obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := he
    obtain ⟨hab', hak', hbk', ha', hb', hlt'⟩ := he'
    have hk := apex_pos hreg ⟨hab, hak, hbk, ha, hb, hlt⟩
    have hk' := apex_pos hreg ⟨hab', hak', hbk', ha', hb', hlt'⟩
    exact base_overlap (R.interiors_disjoint hi) hab hak hbk hab' hak' hbk' ha hb hlt ha' hb' hlt'
      (mul_pos hk hk') hov


/-- x-coordinates of tile vertices on the line `y = 0`. -/
def Sp (R : RegionDissection N) : Set ℝ :=
  {x | ∃ (i : Fin N) (l : Fin 3), (R.tile i).pts l 1 = 0 ∧ x = (R.tile i).pts l 0}

theorem Sp_finite (R : RegionDissection N) : (Sp R).Finite :=
  (Set.finite_range (fun p : Fin N × Fin 3 => (R.tile p.1).pts p.2 0)).subset
    (fun x ⟨i, l, _, h⟩ => ⟨(i, l), h.symm⟩)

theorem xa_mem_Sp {e : BE N} (he : e.Ok R) : e.xa R ∈ Sp R := ⟨e.i, e.a, he.2.2.2.1, rfl⟩
theorem xb_mem_Sp {e : BE N} (he : e.Ok R) : e.xb R ∈ Sp R := ⟨e.i, e.b, he.2.2.2.2.1, rfl⟩

theorem exists_cover (hreg : R.region = Rect W H) (hH : 0 ≤ H) {u : ℝ} (hu0 : 0 ≤ u) (huW : u < W) :
    ∃ e : BE N, e.Ok R ∧ e.xa R ≤ u ∧ u < e.xb R := by
  classical
  have hfin := Sp_finite R
  set B : Finset ℝ := (hfin.toFinset ∪ {W}).filter (fun s => u < s) with hB
  have hne : B.Nonempty := ⟨W, by simp [hB, huW]⟩
  set m := B.min' hne with hm
  have hmB : m ∈ B := Finset.min'_mem _ _
  have hmu : u < m := (Finset.mem_filter.mp hmB).2
  have hmW : m ≤ W := Finset.min'_le _ W (by simp [hB, huW])
  set v := (u + m) / 2 with hv
  have hvu : u < v := by rw [hv]; linarith
  have hvm : v < m := by rw [hv]; linarith
  have hnotB : ∀ s ∈ Sp R, u < s → m ≤ s := fun s hs hus =>
    Finset.min'_le _ s (by simp [hB, hfin.mem_toFinset, hs, hus])
  have hz : mkPt v 0 ∈ R.region := by
    rw [hreg]; exact ⟨by simp; linarith, by simp; linarith, by simp, by simp; exact hH⟩
  rw [← R.covers] at hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  rcases contact_cases (tile_y_nonneg hreg i) hi (by simp) with ⟨l, hl⟩ | ⟨a, b, k, hab, hak, hbk, ha, hb, hlt, hxa, hxb⟩
  · exfalso
    have h0 : (R.tile i).pts l 0 = v := by rw [← hl]; simp
    have h1 : (R.tile i).pts l 1 = 0 := by rw [← hl]; simp
    have := hnotB v ⟨i, l, h1, h0.symm⟩ hvu
    linarith
  · simp only [mkPt_zero] at hxa hxb
    refine ⟨⟨i, a, b, k⟩, ⟨hab, hak, hbk, ha, hb, hlt⟩, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have := hnotB _ (xa_mem_Sp (e := ⟨i, a, b, k⟩) ⟨hab, hak, hbk, ha, hb, hlt⟩) hcon
      have h2 : (R.tile i).pts a 0 = BE.xa R ⟨i, a, b, k⟩ := rfl
      linarith
    · show u < (R.tile i).pts b 0
      linarith


/-- A chain of tile edges on `y = 0` tiling `[u, W]`. -/
inductive Chain (R : RegionDissection N) (W : ℝ) : ℝ → List (BE N) → Prop
  | nil : Chain R W W []
  | cons (e : BE N) (l : List (BE N)) : e.Ok R → Chain R W (e.xb R) l → Chain R W (e.xa R) (e :: l)

theorem exists_chain_aux (hreg : R.region = Rect W H) (hH : 0 ≤ H) :
    ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u ≤ W → (u = 0 ∨ ∃ ep : BE N, ep.Ok R ∧ ep.xb R = u) →
      (((Sp_finite R).toFinset.filter (fun s => u < s)).card = n) → ∃ l, Chain R W u l := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu0 huW hal hcard
    rcases huW.eq_or_lt with rfl | huW
    · exact ⟨[], Chain.nil⟩
    obtain ⟨e, he, hxa, hxb⟩ := exists_cover hreg hH hu0 huW
    have hxae : e.xa R = u := by
      by_contra hne
      have hlt : e.xa R < u := lt_of_le_of_ne hxa hne
      rcases hal with rfl | ⟨ep, hep, hepb⟩
      · have := (vertex_mem_rect hreg e.i e.a).1.1
        have h2 : e.xa R = (R.tile e.i).pts e.a 0 := rfl
        linarith
      · have hepa : ep.xa R < u := by have := hep.2.2.2.2.2; rw [hepb] at this; exact this
        have hov : max (e.xa R) (ep.xa R) < min (e.xb R) (ep.xb R) := by
          rw [hepb, min_eq_right hxb.le]; exact max_lt hlt hepa
        have heq := base_eq hreg he hep hov
        rw [heq, hepb] at hxb
        exact lt_irrefl _ hxb
    have hxbW : e.xb R ≤ W := (vertex_mem_rect hreg e.i e.b).1.2
    have hxbSp := xb_mem_Sp he
    have hlt : ((Sp_finite R).toFinset.filter (fun s => e.xb R < s)).card < n := by
      rw [← hcard]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨e.xb R, ?_, ?_⟩
        · simp [(Sp_finite R).mem_toFinset, hxbSp, hxb]
        · simp
      · intro s hs
        simp only [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, lt_trans hxb hs.2⟩
    obtain ⟨l, hl⟩ := ih _ hlt (e.xb R) (by linarith) hxbW (Or.inr ⟨e, he, rfl⟩) rfl
    refine ⟨e :: l, ?_⟩
    rw [← hxae]
    exact Chain.cons e l he hl

theorem exists_chain (hreg : R.region = Rect W H) (hH : 0 ≤ H) (hW : 0 ≤ W) : ∃ l, Chain R W 0 l :=
  exists_chain_aux hreg hH _ 0 le_rfl hW (Or.inl rfl) rfl


theorem Chain.sum_width {R : RegionDissection N} {W u : ℝ} {l : List (BE N)} (h : Chain R W u l) :
    (l.map (fun e => e.xb R - e.xa R)).sum = W - u := by
  induction h with
  | nil => simp
  | cons e l he _ ih => simp [ih]

theorem Chain.ok {R : RegionDissection N} {W u : ℝ} {l : List (BE N)} (h : Chain R W u l) :
    ∀ e ∈ l, e.Ok R := by
  induction h with
  | nil => simp
  | cons e l he _ ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | h
    · exact he
    · exact ih e' h

end Erdos634.Laczkovich.L1990N
