-- Draft/LaczFormalREG5L1117A.lean -- BM-L1117 (Beeson 1206.1974v7 Lemma 11.17), building blocks only (NOT the lemma):
--   `chord_walk_both`: for a tile with two vertices E, F on adjacent open sides, BOTH the left walk and the right walk E -> F exist and are non-empty
--       (the existing `chord_walk` returns only the walk on the far side of the given tile; its proof already builds both).
--   `walk_gamma_tail`: if every step of a left walk has a gamma corner at an end, at most one gamma corner at each vertex of the line, and the last step has no gamma at the
--       final vertex, then EVERY step has its gamma corner at its tail (printed: "all the tiles on AB above T1 have their gamma angles to the south").
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.BeesonIso3g
import Erdos634.Draft.LaczFormalBZL7h1

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem chord_walk_both (D : RegionDissection N) [HasFansC D] (P : ConvPoly M) (hreg : D.region = P.carrier) (i : Fin M) {t t' : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ht0' : 0 < t') {E F : Plane} (hE : E = (1 - t) • P.v i + t • P.v (i + 1)) (hF : F = (1 - t') • P.v (i + 1) + t' • P.v (i + 1 + 1))
    {i0 : Fin N} {kE kF : Fin 3} (hkE : (D.tile i0).pts kE = E) (hkF : (D.tile i0).pts kF = F) (hEF : E ≠ F) :
    ∃ LL LR, WalkT D (toV2 (F - E)) E F LL ∧ WalkR D (toV2 (F - E)) E F LR ∧ LL ≠ [] ∧ LR ≠ [] := by
  have hvE : ∃ j k, (D.tile j).pts k = E := ⟨i0, kE, hkE⟩
  have hd0 : toV2 (F - E) ≠ 0 := toV2_ne_zero (sub_ne_zero.mpr (Ne.symm hEF))
  obtain ⟨⟨iL, U1, hL⟩, ⟨iR, U2, hR⟩⟩ := both_sides_at_E D P hreg i ht0 ht1 ht0' hE hF hvE hkE hkF hEF
  obtain ⟨hexL, hexR⟩ := exit_F D P hreg i ht1 ht0' hE hF
  obtain ⟨Y1, L1, W1, hno1⟩ := exists_maxwalkT D hd0 hvE
  obtain ⟨Y2, L2, W2, hno2⟩ := exists_maxwalkR D hd0 hvE
  have hL1 : L1 ≠ [] := by
    rintro rfl
    cases W1
    exact hno1 iL U1 hL
  have hL2 : L2 ≠ [] := by
    rintro rfl
    cases W2
    exact hno2 iR U2 hR
  have hY : Y1 = Y2 := ends_coincide D hd0 hL1 hL2 W1 W2 hno1 hno2
  subst hY
  rcases tile_step D hEF hkE hkF with hS | hS
  · obtain ⟨i1, X0, X1, Lt, rfl⟩ : ∃ i1 X0 X1 Lt, L1 = (i1, X0, X1) :: Lt := by
      cases L1 with
      | nil => exact absurd rfl hL1
      | cons e Lt => exact ⟨e.1, e.2.1, e.2.2, Lt, rfl⟩
    cases W1 with
    | cons hS1 W1' =>
      obtain ⟨-, hX1⟩ := left_step_unique D hS1 hS
      subst hX1
      have hLt : Lt = [] := by
        cases Lt with
        | nil => rfl
        | cons e Lt' =>
          exfalso
          cases W1' with
          | cons hS2 _ => exact hexL _ _ hS2
      subst hLt
      cases W1'
      exact ⟨_, L2, WalkT.cons hS1 (WalkT.nil _), W2, by simp, hL2⟩
  · obtain ⟨i1, X0, X1, Lt, rfl⟩ : ∃ i1 X0 X1 Lt, L2 = (i1, X0, X1) :: Lt := by
      cases L2 with
      | nil => exact absurd rfl hL2
      | cons e Lt => exact ⟨e.1, e.2.1, e.2.2, Lt, rfl⟩
    cases W2 with
    | cons hS1 W2' =>
      obtain ⟨-, hX1⟩ := right_step_unique D hS1 hS
      subst hX1
      have hLt : Lt = [] := by
        cases Lt with
        | nil => rfl
        | cons e Lt' =>
          exfalso
          cases W2' with
          | cons hS2 _ => exact hexR _ _ hS2
      subst hLt
      cases W2'
      exact ⟨L1, _, W1, WalkR.cons hS1 (WalkR.nil _), hL1, by simp⟩

/-- **Orientation of gamma corners along a left walk.**  Every step has a gamma corner at one end; at most one gamma corner at each vertex of the line `crs d (. - X0) = 0`;
the last step has no gamma corner at the final vertex `Y`.  Then every step has its gamma corner at its TAIL. -/
theorem walk_gamma_tail (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) {d : V2} {X0 : Plane}
    (hcap : ∀ U, (∃ j k, (D.tile j).pts k = U) → crs d (toV2 (U - X0)) = 0 → cnt D idx U 2 ≤ 1)
    {X Y : Plane} {L : List (Fin N × Plane × Plane)} (W : WalkT D.toRegionDissection d X Y L) :
    crs d (toV2 (X - X0)) = 0 →
    (∀ e ∈ L, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ idx e.1 k = 2) →
    (∀ e ∈ L, e.2.2 = Y → ∀ k, (D.tile e.1).pts k = Y → idx e.1 k ≠ 2) →
    ∀ e ∈ L, ∃ k, (D.tile e.1).pts k = e.2.1 ∧ idx e.1 k = 2 := by
  induction W with
  | nil X => intro _ _ _ e he; exact absurd he (List.not_mem_nil)
  | @cons i X X' Y L hS W ih =>
    intro hXl hnc hY e he
    have hXl' : crs d (toV2 (X' - X0)) = 0 := by
      obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := id hS
      obtain ⟨c, hc, hcw⟩ := hpar.smul
      have hdec : toV2 (X' - X0) = ((toV2 (X' - X)).1 + (toV2 (X - X0)).1, (toV2 (X' - X)).2 + (toV2 (X - X0)).2) := by
        unfold toV2; ext <;> simp
      rw [hdec, hcw]
      unfold crs at hXl ⊢; simp only at hXl ⊢; nlinarith [hXl]
    have hrest := ih hXl' (fun e' he' => hnc e' (List.mem_cons_of_mem _ he'))
      (fun e' he' h => hY e' (List.mem_cons_of_mem _ he') h)
    -- the head step
    have hhead : ∃ k, (D.tile i).pts k = X ∧ idx i k = 2 := by
      obtain ⟨k, hk, hk2⟩ := hnc (i, X, X') (List.mem_cons_self ..)
      rcases hk with hk | hk
      · exact ⟨k, hk, hk2⟩
      · exfalso
        have hk' : (D.tile i).pts k = X' := hk
        by_cases hLe : L = []
        · subst hLe
          have hXY : X' = Y := by cases W; rfl
          subst hXY
          exact hY (i, X, X') (List.mem_cons_self ..) rfl k hk' hk2
        · obtain ⟨e', L', rfl⟩ : ∃ e' L', L = e' :: L' := by
            cases L with
            | nil => exact absurd rfl hLe
            | cons e' L' => exact ⟨e', L', rfl⟩
          have hW' : ∃ X'' , TriStep (D.tile e'.1) d e'.2.1 X'' ∧ e'.2.1 = X' := by
            cases W with
            | cons hS' _ => exact ⟨_, hS', rfl⟩
          obtain ⟨X'', hS', hX'⟩ := hW'
          obtain ⟨k', hk'0, hk'2⟩ := hrest e' (List.mem_cons_self ..)
          rw [hX'] at hk'0
          have hvert : ∃ j k, (D.tile j).pts k = X' := ⟨i, k, hk'⟩
          have := corner_eq_of_cnt_le_one_h1 D idx (hcap X' hvert hXl') hk' hk2 hk'0 hk'2
          subst this
          rw [hX'] at hS'
          exact no_through_step hS hS'
    rcases List.mem_cons.mp he with rfl | he'
    · exact hhead
    · exact hrest e he'

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.chord_walk_both
#print axioms Erdos634.Draft.LaczFormal.RG.walk_gamma_tail
