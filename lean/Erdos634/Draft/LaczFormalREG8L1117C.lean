-- Draft/LaczFormalREG8L1117C.lean -- BM-L1117 chunk C: walk bookkeeping.
--   `walkT_head_param`: the head of the first step of a walk along a side lies at a parameter t in (0,1] of the side.
--   `walkT_last_inv`: inversion of a walk whose list ends with a given step.
--   `walk_gamma_head`: mirror of `walk_gamma_tail`: if every step has a gamma corner at an end, at most one gamma corner per vertex of the line, and no gamma at the START vertex,
--       then EVERY step has its gamma corner at its HEAD (printed, for a leg traversed towards the corner: "their gamma angles are to the south").
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117A

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem walkT_head_param (D : RegionDissection N) (P : ConvPoly M) (i : Fin M) {L' : List (Fin N × Plane × Plane)} {j : Fin N} {X X' : Plane}
    (W : WalkT D (toV2 (P.e i)) (P.v i) (P.v (i + 1)) ((j, X, X') :: L')) :
    X = P.v i ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ X' = (1 - t) • P.v i + t • P.v (i + 1) := by
  obtain ⟨hX, hS, W'⟩ := walkT_cons_inv' W
  subst hX
  refine ⟨rfl, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := id hS
  obtain ⟨c, hc, hcw⟩ := hpar.smul
  obtain ⟨T, hT0, hT, -⟩ := walkT_progress W'
  have e1 : X' - P.v i = c • P.e i := by
    apply toV2_inj'
    rw [hcw]; unfold toV2; ext <;> simp
  have e2 : P.v (i + 1) - X' = T • P.e i := by
    apply toV2_inj'
    rw [hT]; unfold toV2; ext <;> simp
  have hsum : (c + T) • P.e i = P.e i := by
    have : P.e i = (X' - P.v i) + (P.v (i + 1) - X') := by unfold ConvPoly.e; abel
    rw [add_smul, ← e1, ← e2]; exact this.symm
  have hTT : c + T = 1 := by
    have he := P.e_ne_zero P.three_le i
    have : (c + T - 1) • P.e i = 0 := by rw [sub_smul, hsum, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 he
  refine ⟨c, hc, by linarith, ?_⟩
  have : X' = P.v i + c • P.e i := by rw [← e1]; abel
  rw [this]
  unfold ConvPoly.e
  module

theorem walkT_last_inv {D : RegionDissection N} {d : V2} {X Y : Plane} {L0 : List (Fin N × Plane × Plane)} {j : Fin N} {Z Z' : Plane}
    (W : WalkT D d X Y (L0 ++ [(j, Z, Z')])) : WalkT D d X Z L0 ∧ TriStep (D.tile j) d Z Z' ∧ Z' = Y := by
  obtain ⟨W1, W2⟩ := walkT_split W (P := L0) (e := (j, Z, Z')) (Q := []) rfl
  obtain ⟨-, hS, W3⟩ := walkT_cons_inv' W2
  exact ⟨W1, hS, walkT_nil_inv' W3⟩

/-- Mirror of `walk_gamma_tail`: every step has its gamma corner at its HEAD, if there is no gamma corner at the start vertex. -/
theorem walk_gamma_head (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) {d : V2} {X0 : Plane}
    (hcap : ∀ U, (∃ j k, (D.tile j).pts k = U) → crs d (toV2 (U - X0)) = 0 → cnt D idx U 2 ≤ 1)
    {X Y : Plane} {L : List (Fin N × Plane × Plane)} (W : WalkT D.toRegionDissection d X Y L) :
    crs d (toV2 (X - X0)) = 0 →
    (∀ e ∈ L, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ idx e.1 k = 2) →
    (∀ e ∈ L, e.2.1 = X → ∀ k, (D.tile e.1).pts k = X → idx e.1 k ≠ 2) →
    ∀ e ∈ L, ∃ k, (D.tile e.1).pts k = e.2.2 ∧ idx e.1 k = 2 := by
  induction W with
  | nil X => intro _ _ _ e he; exact absurd he (List.not_mem_nil)
  | @cons i X X' Y L hS W ih =>
    intro hXl hnc hX e he
    have hXl' : crs d (toV2 (X' - X0)) = 0 := by
      obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := id hS
      obtain ⟨c, hc, hcw⟩ := hpar.smul
      have hdec : toV2 (X' - X0) = ((toV2 (X' - X)).1 + (toV2 (X - X0)).1, (toV2 (X' - X)).2 + (toV2 (X - X0)).2) := by
        unfold toV2; ext <;> simp
      rw [hdec, hcw]
      unfold crs at hXl ⊢; simp only at hXl ⊢; nlinarith [hXl]
    have hhead : ∃ k, (D.tile i).pts k = X' ∧ idx i k = 2 := by
      obtain ⟨k, hk, hk2⟩ := hnc (i, X, X') (List.mem_cons_self ..)
      rcases hk with hk | hk
      · exact absurd hk2 (hX (i, X, X') (List.mem_cons_self ..) rfl k hk)
      · exact ⟨k, hk, hk2⟩
    have hX' : ∀ e' ∈ L, e'.2.1 = X' → ∀ k, (D.tile e'.1).pts k = X' → idx e'.1 k ≠ 2 := by
      intro e' he' he'1 k hk hk2
      obtain ⟨k', hk', hk2'⟩ := hhead
      have hvert : ∃ j k, (D.tile j).pts k = X' := ⟨i, k', hk'⟩
      have heq := corner_eq_of_cnt_le_one_h1 D idx (hcap X' hvert hXl') hk hk2 hk' hk2'
      have hS' := walkT_mem_step W e' he'
      rw [he'1, heq] at hS'
      exact no_through_step hS hS'
    have hrest := ih hXl' (fun e' he' => hnc e' (List.mem_cons_of_mem _ he')) hX'
    rcases List.mem_cons.mp he with rfl | he'
    · exact hhead
    · exact hrest e he'

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.walk_gamma_head
#print axioms Erdos634.Draft.LaczFormal.RG.walkT_head_param
