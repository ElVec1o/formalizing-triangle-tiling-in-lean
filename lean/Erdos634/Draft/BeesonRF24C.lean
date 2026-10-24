import Erdos634.Draft.BeesonIso2b

/-!
# Beeson (arXiv 1206.1974 v7), Lemma 11.13 on the legs: a leg with no `b` step ends (starts) with the beta corner of the apex tile (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemmas 11.10, 11.13, Theorem 11.18), Rosu, Zhang, Laczkovich (DCG 48 (2012), Sect. 4), Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed gap (see `BeesonIso2b`, `BeesonRF22J`): on a leg the pigeonhole of Lemma 11.13 leaves exactly one beta at the apex `B`.  Here the sharpened pigeonhole:
* `walk_l_last`: a nonempty left walk all of whose steps have a corner of label `l` (beta) at an end, starting at a vertex where no tile with an `l` corner is "not a step end" (`hX`, as in `walk_l_step`),
  with at most one `l` corner at each vertex on the line (`hcap`), has a LAST step whose tile has its `l` corner at the END `Y` of the walk;
* `walk_l_first`: the mirror: if no tile has an `l` corner at `Y` (`cnt Y l = 0`), the FIRST step's tile has its `l` corner at the start `X`;
* `apex_same_tile`: two walks, `X -> B` along `d1` and `B -> Y` along `d2`, all steps with an `l` corner at an end, at most one `l` corner at `B` (`corner_B_counts`): one tile `j` has a step ending at `B` and a step starting at `B`.
Consequence for a leg with `q = 0` (every step has a beta end, `bstep_dist` contrapositive): the apex tile of that leg carries the unique beta at `B`; two legs with `q = 0` give one tile with arms on BOTH legs at `B`.
NOT proved here: that such a tile is impossible (its corner at `B` would be the whole angle `alpha + beta` but a tile corner is `beta`, and `B` also needs an alpha corner): this needs the tile-corner-equals-polygon-angle fan layer, named in internal working notes.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N : ℕ}

theorem crs_step_line (D : CongruentRegionDissection N) {d : V2} {X0 X X' : Plane} {i : Fin N}
    (hS : TriStep (D.tile i) d X X') (hXl : crs d (toV2 (X - X0)) = 0) : crs d (toV2 (X' - X0)) = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := id hS
  obtain ⟨c, hc, hcw⟩ := hpar.smul
  have hdec : toV2 (X' - X0) = ((toV2 (X' - X)).1 + (toV2 (X - X0)).1, (toV2 (X' - X)).2 + (toV2 (X - X0)).2) := by
    unfold toV2; ext <;> simp
  rw [hdec, hcw]
  unfold crs at hXl ⊢; simp only at hXl ⊢; nlinarith [hXl]

theorem walk_l_last (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (l : Fin 3) {d : V2} {X0 : Plane}
    (hcap : ∀ U, (∃ j k, (D.tile j).pts k = U) → crs d (toV2 (U - X0)) = 0 → cnt D idx U l ≤ 1)
    {X Y : Plane} {L : List (Fin N × Plane × Plane)} (W : WalkT D.toRegionDissection d X Y L) :
    L ≠ [] → crs d (toV2 (X - X0)) = 0 →
    (∀ e ∈ L, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ idx e.1 k = l) →
    (∀ i k, (D.tile i).pts k = X → idx i k = l → ∃ Z, TriStep (D.tile i) d Z X) →
    ∃ e ∈ L, e.2.2 = Y ∧ TriStep (D.tile e.1) d e.2.1 e.2.2 ∧ ∃ k, (D.tile e.1).pts k = Y ∧ idx e.1 k = l := by
  induction W with
  | nil X => intro hL; exact absurd rfl hL
  | @cons i X X' Y L hS W ih =>
    intro hL hXl hall hX
    obtain ⟨k, hk, hk2⟩ := hall (i, X, X') (List.mem_cons_self ..)
    rcases hk with hk | hk
    · obtain ⟨Z, hZ⟩ := hX i k hk hk2
      exact absurd hS (fun h => no_through_step hZ h)
    · by_cases hLe : L = []
      · subst hLe
        have hXY : X' = Y := by
          cases W
          rfl
        subst hXY
        exact ⟨(i, X, X'), List.mem_cons_self .., rfl, hS, k, hk, hk2⟩
      · have hXl' := crs_step_line D hS hXl
        have hX' : ∀ i' k', (D.tile i').pts k' = X' → idx i' k' = l → ∃ Z, TriStep (D.tile i') d Z X' := by
          intro i' k' hk' hk2'
          have := corner_eq_of_cnt_le_one_h1 D idx (hcap X' ⟨i, k, hk⟩ hXl') hk hk2 hk' hk2'
          subst this
          exact ⟨X, hS⟩
        obtain ⟨e, he, h1, h2, h3⟩ := ih hLe hXl' (fun e he => hall e (List.mem_cons_of_mem _ he)) hX'
        exact ⟨e, List.mem_cons_of_mem _ he, h1, h2, h3⟩

theorem walk_l_first (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (l : Fin 3) {d : V2} {X0 : Plane}
    (hcap : ∀ U, (∃ j k, (D.tile j).pts k = U) → crs d (toV2 (U - X0)) = 0 → cnt D idx U l ≤ 1)
    {X Y : Plane} {L : List (Fin N × Plane × Plane)} (W : WalkT D.toRegionDissection d X Y L) :
    L ≠ [] → crs d (toV2 (X - X0)) = 0 → cnt D idx Y l = 0 →
    (∀ e ∈ L, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ idx e.1 k = l) →
    ∃ e ∈ L, e.2.1 = X ∧ TriStep (D.tile e.1) d e.2.1 e.2.2 ∧ ∃ k, (D.tile e.1).pts k = X ∧ idx e.1 k = l := by
  induction W with
  | nil X => intro hL; exact absurd rfl hL
  | @cons i X X' Y L hS W ih =>
    intro hL hXl hY0 hall
    obtain ⟨k, hk, hk2⟩ := hall (i, X, X') (List.mem_cons_self ..)
    by_cases hLe : L = []
    · subst hLe
      have hXY : X' = Y := by
        cases W
        rfl
      subst hXY
      rcases hk with hk | hk
      · exact ⟨(i, X, X'), List.mem_cons_self .., rfl, hS, k, hk, hk2⟩
      · have := cnt_pos_of_corner_h1 D idx (show (D.tile i).pts k = X' from hk) hk2
        omega
    · have hXl' := crs_step_line D hS hXl
      obtain ⟨e, he, h1, h2, k', hk', hk2'⟩ := ih hLe hXl' hY0 (fun e he => hall e (List.mem_cons_of_mem _ he))
      rcases hk with hk | hk
      · exact ⟨(i, X, X'), List.mem_cons_self .., rfl, hS, k, hk, hk2⟩
      · -- tile i has its l corner at X', so does tile e.1 (start of e): same tile, a through step
        have hk'' : (D.tile e.1).pts k' = X' := hk'
        have := corner_eq_of_cnt_le_one_h1 D idx (hcap X' ⟨i, k, hk⟩ hXl') hk hk2 hk'' hk2'
        subst this
        rw [h1] at h2
        exact absurd h2 (fun h => no_through_step hS h)

/-- two walks meeting at the apex `B`, every step with an `l` corner at an end, at most one `l` corner at `B`: one tile has a step ending at `B` and a step starting at `B`. -/
theorem apex_same_tile (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (l : Fin 3) {d1 d2 : V2} {A0 B0 : Plane}
    (hcap1 : ∀ U, (∃ j k, (D.tile j).pts k = U) → crs d1 (toV2 (U - A0)) = 0 → cnt D idx U l ≤ 1)
    (hcap2 : ∀ U, (∃ j k, (D.tile j).pts k = U) → crs d2 (toV2 (U - B0)) = 0 → cnt D idx U l ≤ 1)
    {A B C : Plane} {L1 L2 : List (Fin N × Plane × Plane)}
    (W1 : WalkT D.toRegionDissection d1 A B L1) (W2 : WalkT D.toRegionDissection d2 B C L2)
    (hL1 : L1 ≠ []) (hL2 : L2 ≠ []) (hA : crs d1 (toV2 (A - A0)) = 0) (hB : crs d2 (toV2 (B - B0)) = 0)
    (hall1 : ∀ e ∈ L1, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ idx e.1 k = l)
    (hall2 : ∀ e ∈ L2, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ idx e.1 k = l)
    (hXA : ∀ i k, (D.tile i).pts k = A → idx i k = l → ∃ Z, TriStep (D.tile i) d1 Z A)
    (hC : cnt D idx C l = 0) :
    ∃ (j : Fin N) (Z1 Z2 : Plane), TriStep (D.tile j) d1 Z1 B ∧ TriStep (D.tile j) d2 B Z2 := by
  obtain ⟨e1, he1, h1, hS1, k1, hk1, hl1⟩ := walk_l_last D idx l hcap1 W1 hL1 hA hall1 hXA
  obtain ⟨e2, he2, h2, hS2, k2, hk2, hl2⟩ := walk_l_first D idx l hcap2 W2 hL2 hB hC hall2
  have hcB : cnt D idx B l ≤ 1 := hcap2 B ⟨e2.1, k2, hk2⟩ hB
  have := corner_eq_of_cnt_le_one_h1 D idx hcB hk1 hl1 hk2 hl2
  rw [h1] at hS1
  rw [h2] at hS2
  rw [this] at hS1
  exact ⟨e2.1, e1.2.1, e2.2.2, hS1, hS2⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.walk_l_last
#print axioms Erdos634.Draft.LaczFormal.RG.walk_l_first
#print axioms Erdos634.Draft.LaczFormal.RG.apex_same_tile
