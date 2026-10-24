import Mathlib
import Erdos634.Draft.LaczFormal2B6M
import Erdos634.RegionDissection

/-!
# Grid dissections of a rectangle into congruent right triangles (for the "if" parts of DCG48 Thm 3.6 / Cor 3.7)

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Thm 3.6 "if" part), Beeson-Zhang.
`grid`: for `m, n >= 1` and `a, b > 0`, the rectangle `Rect (m a) (n b)` has a `CongruentRegionDissection` (`2 m n` tiles)
with model `triA a b`: glue `m x n` translated copies of `rectC a b` using `mapCongruentRegionDissection` + `unionCongruentRegion`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990O Erdos634.Laczkovich.L2B6M

namespace Erdos634.Laczkovich.L3xxB0

/-- separation by a coordinate hyperplane. -/
theorem disj_halfspaces (i : Fin 2) (c : ℝ) (S1 S2 : Set Plane) (h1 : S1 ⊆ {z | z i ≤ c}) (h2 : S2 ⊆ {z | c ≤ z i}) :
    Disjoint (interior S1) (interior S2) := by
  let f : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have hf : Function.Surjective f := fun r => ⟨EuclideanSpace.single i r, by simp [f]⟩
  have hopen : IsOpenMap f := f.isOpenMap hf
  have e1 : interior {z : Plane | z i ≤ c} = {z | z i < c} := by
    have := hopen.preimage_interior_eq_interior_preimage f.continuous (Set.Iic c)
    rw [interior_Iic] at this
    exact this.symm
  have e2 : interior {z : Plane | c ≤ z i} = {z | c < z i} := by
    have := hopen.preimage_interior_eq_interior_preimage f.continuous (Set.Ici c)
    rw [interior_Ici] at this
    exact this.symm
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have a1 := (e1 ▸ interior_mono h1 hz1 : z ∈ {z : Plane | z i < c})
  have a2 := (e2 ▸ interior_mono h2 hz2 : z ∈ {z : Plane | c < z i})
  simp only [Set.mem_setOf_eq] at a1 a2
  linarith

noncomputable def shift (v : Plane) : Plane ≃ᵃⁱ[ℝ] Plane := AffineIsometryEquiv.constVAdd ℝ Plane v

theorem shift_apply (v z : Plane) : shift v z = v + z := rfl

theorem mem_shift_Rect (W H x y : ℝ) (z : Plane) :
    z ∈ (shift (mkPt x y)) '' (Rect W H) ↔ x ≤ z 0 ∧ z 0 ≤ x + W ∧ y ≤ z 1 ∧ z 1 ≤ y + H := by
  constructor
  · rintro ⟨p, ⟨h0, h1, h2, h3⟩, rfl⟩
    simp [shift_apply, mkPt]
    refine ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨mkPt (z 0 - x) (z 1 - y), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [mkPt]; linarith
    · simp [mkPt]; linarith
    · simp [mkPt]; linarith
    · simp [mkPt]; linarith
    · ext l; fin_cases l <;> simp [shift_apply, mkPt]

theorem hstack {N M : ℕ} (C1 : CongruentRegionDissection N) (C2 : CongruentRegionDissection M) {W W' H : ℝ}
    (hW : 0 ≤ W) (hW' : 0 ≤ W') (h1 : C1.region = Rect W H) (h2 : C2.region = Rect W' H) (hm : C1.model = C2.model) :
    ∃ C : CongruentRegionDissection (N + M), C.region = Rect (W + W') H ∧ C.model = C1.model := by
  have hreg : (mapCongruentRegionDissection (shift (mkPt W 0)) C2).region = {z | W ≤ z 0 ∧ z 0 ≤ W + W' ∧ 0 ≤ z 1 ∧ z 1 ≤ 0 + H} := by
    ext z
    show z ∈ (shift (mkPt W 0)).toAffineEquiv '' C2.region ↔ _
    rw [h2]
    exact mem_shift_Rect W' H W 0 z
  have hd : Disjoint (interior C1.region) (interior (mapCongruentRegionDissection (shift (mkPt W 0)) C2).region) := by
    refine disj_halfspaces 0 W _ _ ?_ ?_
    · rw [h1]; rintro z ⟨_, h, _⟩; exact h
    · rw [hreg]; rintro z ⟨h, _⟩; exact h
  refine ⟨unionCongruentRegion C1 (mapCongruentRegionDissection (shift (mkPt W 0)) C2) hm hd, ?_, rfl⟩
  show C1.region ∪ (mapCongruentRegionDissection (shift (mkPt W 0)) C2).region = _
  rw [hreg, h1]
  ext z
  simp only [Set.mem_union, Set.mem_setOf_eq, Rect]
  constructor
  · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · refine ⟨a, by linarith, c, d⟩
    · refine ⟨by linarith, b, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d⟩
    by_cases hz : z 0 ≤ W
    · exact Or.inl ⟨a, hz, c, d⟩
    · exact Or.inr ⟨by linarith, b, by linarith, by linarith⟩

theorem vstack {N M : ℕ} (C1 : CongruentRegionDissection N) (C2 : CongruentRegionDissection M) {W H H' : ℝ}
    (hH : 0 ≤ H) (hH' : 0 ≤ H') (h1 : C1.region = Rect W H) (h2 : C2.region = Rect W H') (hm : C1.model = C2.model) :
    ∃ C : CongruentRegionDissection (N + M), C.region = Rect W (H + H') ∧ C.model = C1.model := by
  have hreg : (mapCongruentRegionDissection (shift (mkPt 0 H)) C2).region = {z | 0 ≤ z 0 ∧ z 0 ≤ 0 + W ∧ H ≤ z 1 ∧ z 1 ≤ H + H'} := by
    ext z
    show z ∈ (shift (mkPt 0 H)).toAffineEquiv '' C2.region ↔ _
    rw [h2]
    exact mem_shift_Rect W H' 0 H z
  have hd : Disjoint (interior C1.region) (interior (mapCongruentRegionDissection (shift (mkPt 0 H)) C2).region) := by
    refine disj_halfspaces 1 H _ _ ?_ ?_
    · rw [h1]; rintro z ⟨_, _, _, h⟩; exact h
    · rw [hreg]; rintro z ⟨_, _, h, _⟩; exact h
  refine ⟨unionCongruentRegion C1 (mapCongruentRegionDissection (shift (mkPt 0 H)) C2) hm hd, ?_, rfl⟩
  show C1.region ∪ (mapCongruentRegionDissection (shift (mkPt 0 H)) C2).region = _
  rw [hreg, h1]
  ext z
  simp only [Set.mem_union, Set.mem_setOf_eq, Rect]
  constructor
  · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · exact ⟨a, b, c, by linarith⟩
    · exact ⟨a, by linarith, by linarith, d⟩
  · rintro ⟨a, b, c, d⟩
    by_cases hz : z 1 ≤ H
    · exact Or.inl ⟨a, b, c, hz⟩
    · exact Or.inr ⟨a, by linarith, by linarith, d⟩

/-- a row of `k + 1` cells. -/
theorem row (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = Rect ((k + 1) * a) b ∧ C.model = (rectC a b ha hb).model := by
  induction k with
  | zero => exact ⟨2, rectC a b ha hb, by simpa using rectC_region a b ha hb, rfl⟩
  | succ k ih =>
    obtain ⟨N, C, hr, hm⟩ := ih
    obtain ⟨C', hr', hm'⟩ := hstack C (rectC a b ha hb) (W := (k + 1) * a) (W' := a) (by positivity) ha.le hr
      (rectC_region a b ha hb) hm
    exact ⟨_, C', by rw [hr']; congr 1; push_cast; ring, hm'.trans hm⟩

/-- the `(k+1) x (l+1)` grid. -/
theorem grid (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = Rect ((k + 1) * a) ((l + 1) * b) ∧
      C.model = (rectC a b ha hb).model := by
  induction l with
  | zero =>
    obtain ⟨N, C, hr, hm⟩ := row a b ha hb k
    exact ⟨N, C, by simpa using hr, hm⟩
  | succ l ih =>
    obtain ⟨N, C, hr, hm⟩ := ih
    obtain ⟨N2, C2, hr2, hm2⟩ := row a b ha hb k
    obtain ⟨C', hr', hm'⟩ := vstack C C2 (W := (k + 1) * a) (H := (l + 1) * b) (H' := b) (by positivity) hb.le hr hr2
      (hm.trans hm2.symm)
    exact ⟨_, C', by rw [hr']; congr 1; push_cast; ring, hm'.trans hm⟩

end Erdos634.Laczkovich.L3xxB0

#print axioms Erdos634.Laczkovich.L3xxB0.grid
