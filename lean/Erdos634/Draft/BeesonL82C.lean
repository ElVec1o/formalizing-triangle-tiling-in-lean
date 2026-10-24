import Erdos634.Draft.BeesonL82B

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP M1b/M2b: the maximal c-run `R` on a wall `[Q, Y]` and its straddle facts (`run_core`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`run_core`: wall `[Q, Y]` (functional `g = g0 + eps * cross (Y-Q) (. - Q)`), a near (c) chain edge `ec` and a far (non-c) chain edge `e0` starting at `Q` along the ray, no chain edge of either side
straddling `Y`, `NoRelation D`.  Then there is `R = Q + rho (Y-Q)`, `0 < rho <= 1`, with: every near edge inside `[Q,R]` a `c` edge; a near non-`c` edge starting at `R` along the ray;
NO near straddle at `Q` or `R`; NO far straddle at `Q`; and a far chain edge with `R` in its open interior (the strengthened (iv), `PivStrong`).
The case "all near edges up to `Y` are `c`" is impossible (`run_relation_contra` on `[Q, Y]`).
-/

open Erdos634.Geometry Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.Draft.BeesonL81

namespace Erdos634.Draft.BeesonL82

variable {N : ℕ}

theorem wall_line (Q Y : Plane) (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ) (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) :
    ∀ y ∈ segment ℝ Q Y, g y = g0 := by
  intro y hy
  obtain ⟨s, -, -, rfl⟩ := seg_param hy
  rw [hgf]
  have : cross (Y - Q) (Q + s • (Y - Q) - Q) = 0 := by
    rw [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]
  rw [this, mul_zero, add_zero]

theorem pt_on_ray {Q Y : Plane} (hv : Y - Q ≠ 0) {g : Plane →ₗ[ℝ] ℝ} {g0 : ℝ} (hg : g ≠ 0) (hQ : g Q = g0) (hY : g Y = g0)
    {D : Dissection N} {e : Fin N × Fin 3} (he : e ∈ D.lineChain g g0) {x k : ℝ} (hk : k ≠ 0) :
    ∃ a b : ℝ, (D.tile e.1).pts e.2 = (Q + x • (Y - Q)) + a • (k • (Y - Q)) ∧
      (D.tile e.1).pts (e.2 + 1) = (Q + x • (Y - Q)) + b • (k • (Y - Q)) := by
  obtain ⟨c1, c2⟩ := lineChain_cross D hg hQ hY he
  obtain ⟨a, ha⟩ := pt_param (p := (D.tile e.1).pts e.2) hv c1 (x := x) hk
  obtain ⟨b, hb⟩ := pt_param (p := (D.tile e.1).pts (e.2 + 1)) hv c2 (x := x) hk
  exact ⟨a, b, ha, hb⟩

theorem run_core (D : CongruentDissection N) (hno : NoRelation D) {Q Y : Plane} (hQY : Q ≠ Y)
    (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ) (hg : g ≠ 0) (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q))
    (hint : openSegment ℝ Q Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ Q Y, ∀ i, y ∉ interior (D.tile i).carrier)
    {ec : Fin N × Fin 3} (hec : ec ∈ D.toDissection.lineChain g g0) {sc : ℝ} (hsc : 0 < sc)
    (aec : ((D.tile ec.1).pts ec.2 = Q ∧ (D.tile ec.1).pts (ec.2 + 1) = Q + sc • (Y - Q)) ∨
           ((D.tile ec.1).pts (ec.2 + 1) = Q ∧ (D.tile ec.1).pts ec.2 = Q + sc • (Y - Q)))
    (hcc : elen D ec = sideLen D 2)
    {e0 : Fin N × Fin 3} (he0 : e0 ∈ D.toDissection.lineChain (-g) (-g0)) {s0 : ℝ} (hs0 : 0 < s0)
    (a0 : ((D.tile e0.1).pts e0.2 = Q ∧ (D.tile e0.1).pts (e0.2 + 1) = Q + s0 • (Y - Q)) ∨
           ((D.tile e0.1).pts (e0.2 + 1) = Q ∧ (D.tile e0.1).pts e0.2 = Q + s0 • (Y - Q)))
    (hnc : elen D e0 ≠ sideLen D 2)
    (hYn : ∀ e ∈ D.toDissection.lineChain g g0, Y ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    (hYf : ∀ e ∈ D.toDissection.lineChain (-g) (-g0), Y ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ e ∈ D.toDissection.lineChain g g0, (D.tile e.1).edge e.2 ⊆ segment ℝ Q (Q + ρ • (Y - Q)) → elen D e = sideLen D 2) ∧
      (∃ eb ∈ D.toDissection.lineChain g g0, (D.tile eb.1).edge eb.2 ⊆ segment ℝ Q Y ∧ elen D eb ≠ sideLen D 2 ∧ ∃ t : ℝ, 0 < t ∧
         (((D.tile eb.1).pts eb.2 = Q + ρ • (Y - Q) ∧ (D.tile eb.1).pts (eb.2 + 1) = Q + ρ • (Y - Q) + t • (Y - Q)) ∨
          ((D.tile eb.1).pts (eb.2 + 1) = Q + ρ • (Y - Q) ∧ (D.tile eb.1).pts eb.2 = Q + ρ • (Y - Q) + t • (Y - Q)))) ∧
      (∀ e ∈ D.toDissection.lineChain g g0, Q ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ∧
          Q + ρ • (Y - Q) ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) ∧
      (∀ e ∈ D.toDissection.lineChain (-g) (-g0), Q ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) ∧
      (∃ e ∈ D.toDissection.lineChain (-g) (-g0),
          Q + ρ • (Y - Q) ∈ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) := by
  classical
  have hv : Y - Q ≠ 0 := sub_ne_zero.mpr hQY.symm
  have hgQ : g Q = g0 := wall_line Q Y g g0 eps hgf Q (left_mem_segment _ _ _)
  have hgY : g Y = g0 := wall_line Q Y g g0 eps hgf Y (right_mem_segment _ _ _)
  have hS : segment ℝ Q Y ⊆ {y | g y = g0} := fun y hy => wall_line Q Y g g0 eps hgf y hy
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have hgQ' : (-g) Q = -g0 := by simp [hgQ]
  have hgY' : (-g) Y = -g0 := by simp [hgY]
  have hS' : segment ℝ Q Y ⊆ {y | (-g) y = -g0} := fun y hy => by simp [wall_line Q Y g g0 eps hgf y hy]
  -- generic exclusion of a straddle at `X = Q + x • (Y - Q)` by a starting edge
  -- the maximal run
  obtain ⟨R, hRmem, hRrun, hcase⟩ := max_run D.toDissection g g0 hQY (fun e => elen D e = sideLen D 2)
  rcases hcase with hall | ⟨eb, hebm, hebsub, hebnc, t, ht, hebend⟩
  · -- every near edge inside [Q, Y] is a c edge: contradiction on the whole wall
    exfalso
    have hq : ∀ e ∈ D.toDissection.lineChain g g0, Q ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
      intro e he hQe
      obtain ⟨a, b, ha, hb⟩ := pt_on_ray hv hg hgQ hgY he (x := 0) (k := 1) one_ne_zero
      simp only [zero_smul, add_zero, one_smul] at ha hb
      rcases aec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact no_straddle_ray D.toDissection g g0 hg hv hec he hsc (Or.inl ⟨h1, h2⟩) ha hb hQe
      · exact no_straddle_ray D.toDissection g g0 hg hv hec he hsc (Or.inr ⟨h1, h2⟩) ha hb hQe
    have hq' : ∀ e ∈ D.toDissection.lineChain (-g) (-g0), Q ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
      intro e he hQe
      obtain ⟨a, b, ha, hb⟩ := pt_on_ray hv hg' hgQ' hgY' he (x := 0) (k := 1) one_ne_zero
      simp only [zero_smul, add_zero, one_smul] at ha hb
      exact no_straddle_ray D.toDissection (-g) (-g0) hg' hv he0 he hs0 a0 ha hb hQe
    refine run_relation_contra D hno g g0 hg hQY hS hint hwall ?_ ?_ (fun e he hsub => hall e he hsub) he0 hs0 ?_ hnc
    · rintro ⟨e, he, h | h⟩
      · exact hq e he h
      · exact hYn e he h
    · rintro ⟨e, he, h | h⟩
      · exact hq' e he h
      · exact hYf e he h
    · simpa using a0
  · obtain ⟨ρ, hρ0, hρ1, hRe⟩ := seg_param hRmem
    subst hRe
    have hq : ∀ e ∈ D.toDissection.lineChain g g0, Q ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
      intro e he hQe
      obtain ⟨a, b, ha, hb⟩ := pt_on_ray hv hg hgQ hgY he (x := 0) (k := 1) one_ne_zero
      simp only [zero_smul, add_zero, one_smul] at ha hb
      rcases aec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact no_straddle_ray D.toDissection g g0 hg hv hec he hsc (Or.inl ⟨h1, h2⟩) ha hb hQe
      · exact no_straddle_ray D.toDissection g g0 hg hv hec he hsc (Or.inr ⟨h1, h2⟩) ha hb hQe
    have hq' : ∀ e ∈ D.toDissection.lineChain (-g) (-g0), Q ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
      intro e he hQe
      obtain ⟨a, b, ha, hb⟩ := pt_on_ray hv hg' hgQ' hgY' he (x := 0) (k := 1) one_ne_zero
      simp only [zero_smul, add_zero, one_smul] at ha hb
      exact no_straddle_ray D.toDissection (-g) (-g0) hg' hv he0 he hs0 a0 ha hb hQe
    have hρpos : 0 < ρ := by
      rcases hρ0.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h] at hebend
        simp only [zero_smul, add_zero] at hebend
        have := chain_edges_eq_of_ray D.toDissection g g0 hg hv hebm hec ht hsc hebend aec
        subst this
        exact hebnc hcc
    have hRne : Q + ρ • (Y - Q) ≠ Q := by
      intro h
      have : ρ • (Y - Q) = 0 := by simpa using h
      rcases smul_eq_zero.mp this with h' | h'
      · exact hρpos.ne' h'
      · exact hv h'
    refine ⟨ρ, hρpos, hρ1, hRrun, ⟨eb, hebm, hebsub, hebnc, t, ht, hebend⟩, ?_, hq', ?_⟩
    · intro e he
      refine ⟨hq e he, ?_⟩
      intro hRe
      obtain ⟨a, b, ha, hb⟩ := pt_on_ray hv hg hgQ hgY he (x := ρ) (k := 1) one_ne_zero
      simp only [one_smul] at ha hb
      exact no_straddle_ray D.toDissection g g0 hg hv hebm he ht hebend ha hb hRe
    · by_contra hno'
      push Not at hno'
      obtain ⟨hS1, hint1, hwall1⟩ := wall_restrict D.toDissection g g0 hRmem hRne hS hint hwall
      have hs : segment ℝ Q (Q + ρ • (Y - Q)) ⊆ {y | g y = g0} := hS1
      refine run_relation_contra D hno g g0 hg hRne.symm hs hint1 hwall1 ?_ ?_ (fun e he hsub => hRrun e he hsub) he0
        (s := s0 / ρ) (div_pos hs0 hρpos) ?_ hnc
      · rintro ⟨e, he, h | h⟩
        · exact hq e he h
        · obtain ⟨a, b, ha, hb⟩ := pt_on_ray hv hg hgQ hgY he (x := ρ) (k := 1) one_ne_zero
          simp only [one_smul] at ha hb
          exact no_straddle_ray D.toDissection g g0 hg hv hebm he ht hebend ha hb h
      · rintro ⟨e, he, h | h⟩
        · exact hq' e he h
        · exact hno' e he h
      · have hconv : Q + s0 • (Y - Q) = Q + (s0 / ρ) • (Q + ρ • (Y - Q) - Q) := by
          rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hρpos.ne']
        rw [← hconv]; exact a0

end Erdos634.Draft.BeesonL82

#print axioms Erdos634.Draft.BeesonL82.run_core
#print axioms Erdos634.Draft.BeesonL82.pt_on_ray
