import Erdos634.Draft.BeesonL77F

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP 1: the one-sided side partition (`side_part_one_sided`) and wall restriction

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemmas 7.2 (i), 7.4, 7.5, Cor. 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`side_part_one_sided` is the one-sided partition of a wall `[X, Y]` by the tile edges of ONE side (`lineChain f c0`, the tiles in `{f <= c0}`):
EITHER some chain edge has `X` or `Y` in its open interior (the strengthened (iv), `PivStrong`-type straddle), OR the chain edges inside `[X, Y]` partition it
(lengths sum to `dist X Y`, pairwise meet in at most a point, chain adjacency).  This is `interior_segment_walk` with the `hNS` hypothesis discharged by
`hNS_or_straddle`; the collinearity input of `hNS_or_straddle` is `lineChain_cross`.
`wall_restrict`: a point `Z != X` of a wall gives the wall `[X, Z]` (so the same lemma applies to every initial sub-run, the shape needed for the maximal run of `c` edges).
-/

open Erdos634.Geometry Erdos634.BeesonSegWalk Erdos634.Draft.BeesonL77

namespace Erdos634.Draft.BeesonL81

variable {N : ℕ}

theorem cross_eq_zero_of_ker {f : Plane →ₗ[ℝ] ℝ} (hf : f ≠ 0) {v w : Plane} (hv : f v = 0) (hw : f w = 0) :
    cross v w = 0 := by
  have hd : ∀ u : Plane, f u = f (EuclideanSpace.single 0 (1 : ℝ)) * u 0 + f (EuclideanSpace.single 1 (1 : ℝ)) * u 1 := by
    intro u
    have : u = u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]; simp [mul_comm]
  set a := f (EuclideanSpace.single 0 (1 : ℝ))
  set b := f (EuclideanSpace.single 1 (1 : ℝ))
  have hv' := hd v
  have hw' := hd w
  rw [hv] at hv'; rw [hw] at hw'
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf
    ext u
    rw [hd u, hcon.1, hcon.2]; simp
  unfold cross
  rcases hab with h | h
  · apply mul_left_cancel₀ h
    rw [mul_zero]
    have e1 : a * v 0 = -(b * v 1) := by linarith
    have e2 : a * w 0 = -(b * w 1) := by linarith
    calc a * (v 0 * w 1 - v 1 * w 0) = (a * v 0) * w 1 - v 1 * (a * w 0) := by ring
      _ = 0 := by rw [e1, e2]; ring
  · apply mul_left_cancel₀ h
    rw [mul_zero]
    have e1 : b * v 1 = -(a * v 0) := by linarith
    have e2 : b * w 1 = -(a * w 0) := by linarith
    calc b * (v 0 * w 1 - v 1 * w 0) = v 0 * (b * w 1) - (b * v 1) * w 0 := by ring
      _ = 0 := by rw [e1, e2]; ring

/-- Chain edges of the line `{f = c0}` are collinear with any segment `[X, Y]` of that line. -/
theorem lineChain_cross (D : Dissection N) {f : Plane →ₗ[ℝ] ℝ} {c0 : ℝ} (hf : f ≠ 0) {X Y : Plane}
    (hX : f X = c0) (hY : f Y = c0) {e : Fin N × Fin 3} (he : e ∈ D.lineChain f c0) :
    cross (Y - X) ((D.tile e.1).pts e.2 - X) = 0 ∧ cross (Y - X) ((D.tile e.1).pts (e.2 + 1) - X) = 0 := by
  obtain ⟨h1, h2, -⟩ := Dissection.mem_lineChain.mp he
  have hv : f (Y - X) = 0 := by rw [map_sub, hX, hY]; ring
  exact ⟨cross_eq_zero_of_ker hf hv (by rw [map_sub, h1, hX]; ring),
    cross_eq_zero_of_ker hf hv (by rw [map_sub, h2, hX]; ring)⟩

/-- Some chain edge of `lineChain f c0` has `X` or `Y` in its open interior. -/
def Straddles (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (X Y : Plane) : Prop :=
  ∃ e ∈ D.lineChain f c0, X ∈ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ∨
    Y ∈ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))

/-- **One-sided side partition.**  Either a chain edge straddles an endpoint, or the chain edges inside `[X, Y]` partition it into a chain. -/
theorem side_part_one_sided (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0) {X Y : Plane}
    (hXY : X ≠ Y) (hS : segment ℝ X Y ⊆ {y | f y = c0})
    (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier) :
    Straddles D f c0 X Y ∨
    ∃ part : Finset (Fin N × Fin 3), part ⊆ D.lineChain f c0 ∧
      (∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) ∧
      (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
        ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton) ∧
      ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = dist X Y ∧
      ∀ e ∈ part, ∀ Z, (Z = (D.tile e.1).pts e.2 ∨ Z = (D.tile e.1).pts (e.2 + 1)) → Z ≠ X → Z ≠ Y →
        ∃ e' ∈ part, e' ≠ e ∧ (Z = (D.tile e'.1).pts e'.2 ∨ Z = (D.tile e'.1).pts (e'.2 + 1)) := by
  have hX : f X = c0 := hS (left_mem_segment _ _ _)
  have hY : f Y = c0 := hS (right_mem_segment _ _ _)
  rcases hNS_or_straddle D hXY (D.lineChain f c0) (fun e he => lineChain_cross D hf hX hY he) with h | h
  · exact Or.inr (interior_segment_walk D f c0 hf hXY hS hint hwall h)
  · exact Or.inl h

/-- `Z ∈ [X, Y]`, `Z ≠ X` gives `(X, Z) ⊆ (X, Y)`. -/
theorem openSegment_sub_of_mem {X Y Z : Plane} (hZ : Z ∈ segment ℝ X Y) (hZX : Z ≠ X) :
    openSegment ℝ X Z ⊆ openSegment ℝ X Y := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hZ
  have htp : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso; apply hZX; rw [← h] at hst ⊢; have : s = 1 := by linarith
      subst this; simp
  rintro w ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a + b * s, b * t, by positivity, by positivity, ?_, ?_⟩
  · have : b * s + b * t = b := by rw [← mul_add, hst, mul_one]
    linarith
  · simp only [smul_add, smul_smul, add_smul]; abel

/-- **Wall restriction.**  A wall `[X, Y]` and `Z ∈ [X, Y]`, `Z ≠ X`, give the wall hypotheses for `[X, Z]`. -/
theorem wall_restrict (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) {X Y Z : Plane}
    (hZ : Z ∈ segment ℝ X Y) (hZX : Z ≠ X) (hS : segment ℝ X Y ⊆ {y | f y = c0})
    (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier) :
    segment ℝ X Z ⊆ {y | f y = c0} ∧ openSegment ℝ X Z ⊆ interior D.target.carrier ∧
      (∀ y ∈ openSegment ℝ X Z, ∀ i, y ∉ interior (D.tile i).carrier) := by
  have hsub : segment ℝ X Z ⊆ segment ℝ X Y :=
    (convex_segment X Y).segment_subset (left_mem_segment _ _ _) hZ
  have ho := openSegment_sub_of_mem hZ hZX
  exact ⟨hsub.trans hS, ho.trans hint, fun y hy => hwall y (ho hy)⟩

/-- Initial sub-run partition: for `Z ∈ [X, Y]`, `Z ≠ X`: a straddle at `X`/`Z`, or the partition of `[X, Z]`. -/
theorem side_part_prefix (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0) {X Y Z : Plane}
    (hZ : Z ∈ segment ℝ X Y) (hZX : Z ≠ X) (hS : segment ℝ X Y ⊆ {y | f y = c0})
    (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier) :
    Straddles D f c0 X Z ∨
    ∃ part : Finset (Fin N × Fin 3), part ⊆ D.lineChain f c0 ∧
      (∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ X Z) ∧
      ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = dist X Z := by
  obtain ⟨h1, h2, h3⟩ := wall_restrict D f c0 hZ hZX hS hint hwall
  rcases side_part_one_sided D f c0 hf hZX.symm h1 h2 h3 with h | ⟨p, hp, hin, -, hsum, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp, hin, hsum⟩

end Erdos634.Draft.BeesonL81

#print axioms Erdos634.Draft.BeesonL81.side_part_one_sided
#print axioms Erdos634.Draft.BeesonL81.wall_restrict
#print axioms Erdos634.Draft.BeesonL81.side_part_prefix
