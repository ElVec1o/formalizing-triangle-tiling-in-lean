import Erdos634.Draft.BeesonL83B
import Erdos634.MarchInduction

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP O1a: the maximal wall along a ray (`maximal_wall`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`maximal_wall`: if `Q` is an interior point of the target, `Q` is a vertex, and some tile edge runs from `Q` to `Q + s0 d`, then among the internal segments `[Q, Q + t d]` (with `t >= s0`)
there is a longest one (the vertices on a line are finitely many), and NO tile edge on the line through `Q` in direction `d` has the far end `Y = Q + t d` in its open interior
(otherwise its farther endpoint would give a longer internal segment).  No topology of `sup` is used.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL81 Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77
  Erdos634.Draft.BeesonL82 Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL83

variable {N : ℕ}

theorem int_seg_of_vertex (D : Dissection N) {Q E : Plane} (hQ : Q ∈ interior D.target.carrier) (hE : E ∈ D.target.carrier) :
    openSegment ℝ Q E ⊆ interior D.target.carrier := fun _ hx =>
  D.target.convex.openSegment_interior_closure_subset_interior hQ (subset_closure hE) hx

theorem seg_ray_param {Q d : Plane} {e : ℝ} (he : 0 ≤ e) {P : Plane} (hP : P ∈ segment ℝ Q (Q + e • d)) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ e ∧ P = Q + x • d := by
  obtain ⟨u, h0, h1, rfl⟩ := seg_param hP
  refine ⟨u * e, mul_nonneg h0 he, by nlinarith, ?_⟩
  rw [add_sub_cancel_left, smul_smul]

theorem ray_seg_mem {Q d : Plane} {x e : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ e) : Q + x • d ∈ segment ℝ Q (Q + e • d) := by
  rcases h0.eq_or_lt with rfl | hx
  · rw [zero_smul, add_zero]; exact left_mem_segment _ _ _
  · have he : 0 < e := lt_of_lt_of_le hx h1
    have := pt_on_seg (X := Q) (v := d) he h0 h1
    exact this

theorem maximal_wall (D : Dissection N) {Q d : Plane} (hd : d ≠ 0) (hQ : Q ∈ interior D.target.carrier)
    {s0 : ℝ} (hs0 : 0 < s0) {i0 : Fin N} {m0 : Fin 3}
    (h0 : ((D.tile i0).pts m0 = Q ∧ (D.tile i0).pts (m0 + 1) = Q + s0 • d) ∨
          ((D.tile i0).pts (m0 + 1) = Q ∧ (D.tile i0).pts m0 = Q + s0 • d)) :
    ∃ t : ℝ, s0 ≤ t ∧ InternalSeg D Q (Q + t • d) ∧
      ∀ (i : Fin N) (m : Fin 3) (a b : ℝ), (D.tile i).pts m = Q + a • d → (D.tile i).pts (m + 1) = Q + b • d →
        Q + t • d ∉ openSegment ℝ ((D.tile i).pts m) ((D.tile i).pts (m + 1)) := by
  classical
  -- the base internal segment
  have hbase : InternalSeg D Q (Q + s0 • d) := by
    have hne : Q ≠ Q + s0 • d := by
      intro h
      have : s0 • d = 0 := by simpa using h.symm
      rcases smul_eq_zero.mp this with h' | h'
      · exact hs0.ne' h'
      · exact hd h'
    have hQv : IsVert D Q := by rcases h0 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact ⟨i0, _, h⟩
    have hEv : IsVert D (Q + s0 • d) := by rcases h0 with ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨i0, _, h⟩
    refine ⟨hne, hQv, hEv, ?_, int_seg_of_vertex D hQ ?_⟩
    · intro P hP
      refine ⟨i0, ?_⟩
      have hsub : segment ℝ Q (Q + s0 • d) ⊆ (D.tile i0).edge m0 := by
        unfold Tri.edge
        rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, segment_symm]
      exact Erdos634.SideWall.edge_subset_frontier (D.tile i0) m0 (hsub hP)
    · rcases h0 with ⟨-, h⟩ | ⟨-, h⟩ <;> (rw [← h]; exact Erdos634.MarchInduction.pts_mem_target D i0 _)
  -- finiteness
  let W : Set ℝ := {t | s0 ≤ t ∧ InternalSeg D Q (Q + t • d)}
  have hWfin : W.Finite := by
    have hS : {t : ℝ | Q + t • d ∈ (vtxSet D : Set Plane)}.Finite := by
      refine Set.Finite.preimage (f := fun t : ℝ => Q + t • d) ?_ (Finset.finite_toSet _)
      intro a _ b _ hab
      exact coef_eq hd hab
    refine hS.subset ?_
    intro t ht
    obtain ⟨j, k, hjk⟩ := ht.2.2.2.1
    exact mem_vtxSet.mpr ⟨j, k, hjk⟩
  have hWne : W.Nonempty := ⟨s0, le_refl _, hbase⟩
  obtain ⟨t, ht, htmax⟩ := Set.exists_max_image W id hWfin hWne
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro i m a b ha hb hY
  obtain ⟨θ1, θ2, hθ1, hθ2, hθ, hYeq⟩ := hY
  rw [ha, hb] at hYeq
  -- t is strictly between a and b
  have htab : t = θ1 * a + θ2 * b := by
    have h1 : (θ1 • (Q + a • d) + θ2 • (Q + b • d)) = Q + (θ1 * a + θ2 * b) • d := by
      have : θ1 • Q + θ2 • Q = Q := by rw [← add_smul, hθ, one_smul]
      calc θ1 • (Q + a • d) + θ2 • (Q + b • d) = (θ1 • Q + θ2 • Q) + (θ1 * a + θ2 * b) • d := by
            simp only [smul_add, smul_smul, add_smul]; abel
        _ = _ := by rw [this]
    rw [h1] at hYeq
    exact coef_eq hd hYeq.symm
  have hne : (D.tile i).pts m ≠ (D.tile i).pts (m + 1) := fun h =>
    (by decide : ∀ m : Fin 3, m ≠ m + 1) m ((D.tile i).indep.injective h)
  have hab : a ≠ b := by
    intro h; apply hne; rw [ha, hb, h]
  -- extension lemma
  have ext : ∀ e : ℝ, t < e → IsVert D (Q + e • d) → (∀ P ∈ segment ℝ (Q + t • d) (Q + e • d), ∃ j, P ∈ frontier (D.tile j).carrier) →
      False := by
    intro e hte hEv hfr
    have hs0e : s0 ≤ e := le_trans ht.1 hte.le
    have he0 : 0 < e := lt_of_lt_of_le hs0 hs0e
    have hneE : Q ≠ Q + e • d := by
      intro h
      have : e • d = 0 := by simpa using h.symm
      rcases smul_eq_zero.mp this with h' | h'
      · exact he0.ne' h'
      · exact hd h'
    have hEt : Q + e • d ∈ D.target.carrier := by
      obtain ⟨j, k, hjk⟩ := hEv; rw [← hjk]; exact Erdos634.MarchInduction.pts_mem_target D j k
    have hWe : InternalSeg D Q (Q + e • d) := by
      refine ⟨hneE, ht.2.2.1, hEv, ?_, int_seg_of_vertex D hQ hEt⟩
      intro P hP
      obtain ⟨x, hx0, hxe, rfl⟩ := seg_ray_param he0.le hP
      by_cases hxt : x ≤ t
      · exact ht.2.2.2.2.1 _ (ray_seg_mem hx0 hxt)
      · push Not at hxt
        apply hfr
        have h1 := pt_on_seg (X := Q + t • d) (v := d) (s := e - t) (u := x - t) (by linarith) (by linarith) (by linarith)
        have e1 : Q + t • d + (e - t) • d = Q + e • d := by module
        have e2 : Q + t • d + (x - t) • d = Q + x • d := by module
        rwa [e1, e2] at h1
    have := htmax e ⟨hs0e, hWe⟩
    simp only [id] at this
    linarith
  have hvert : ∀ k : Fin 3, (D.tile i).pts k ∈ D.target.carrier := fun k => Erdos634.MarchInduction.pts_mem_target D i k
  have hedgefr : ∀ P ∈ (D.tile i).edge m, P ∈ frontier (D.tile i).carrier := fun P hP =>
    Erdos634.SideWall.edge_subset_frontier (D.tile i) m hP
  have hedgesub : ∀ (e f : ℝ), (D.tile i).edge m = segment ℝ (Q + f • d) (Q + e • d) ∨ (D.tile i).edge m = segment ℝ (Q + e • d) (Q + f • d) →
      f ≤ t → t ≤ e → ∀ P ∈ segment ℝ (Q + t • d) (Q + e • d), ∃ j, P ∈ frontier (D.tile j).carrier := by
    intro e f hE hft hte P hP
    refine ⟨i, hedgefr P ?_⟩
    have hf : Q + f • d ∈ segment ℝ (Q + f • d) (Q + e • d) := left_mem_segment _ _ _
    have hsubL : segment ℝ (Q + t • d) (Q + e • d) ⊆ segment ℝ (Q + f • d) (Q + e • d) := by
      refine (convex_segment _ _).segment_subset ?_ (right_mem_segment _ _ _)
      have := ray_seg_mem (Q := Q + f • d) (d := d) (x := t - f) (e := e - f) (by linarith) (by linarith)
      have e1 : Q + f • d + (t - f) • d = Q + t • d := by module
      have e2 : Q + f • d + (e - f) • d = Q + e • d := by module
      rwa [e1, e2] at this
    rcases hE with hE | hE
    · rw [hE]; exact hsubL hP
    · rw [hE, segment_symm]; exact hsubL hP
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · -- a < b : far end is pts (m+1)
    have e1 : t - a = θ2 * (b - a) := by rw [htab, show θ1 = 1 - θ2 by linarith]; ring
    have e2 : b - t = θ1 * (b - a) := by rw [htab, show θ2 = 1 - θ1 by linarith]; ring
    have hat : a < t := by linarith [mul_pos hθ2 (sub_pos.2 hlt)]
    have hbt : t < b := by linarith [mul_pos hθ1 (sub_pos.2 hlt)]
    refine ext b hbt ⟨i, m + 1, hb⟩ (hedgesub b a (Or.inl ?_) hat.le hbt.le)
    unfold Tri.edge; rw [ha, hb]
  · have e1 : t - b = θ1 * (a - b) := by rw [htab, show θ2 = 1 - θ1 by linarith]; ring
    have e2 : a - t = θ2 * (a - b) := by rw [htab, show θ1 = 1 - θ2 by linarith]; ring
    have hat : b < t := by linarith [mul_pos hθ1 (sub_pos.2 hgt)]
    have hbt : t < a := by linarith [mul_pos hθ2 (sub_pos.2 hgt)]
    refine ext a hbt ⟨i, m, ha⟩ (hedgesub a b (Or.inr ?_) hat.le hbt.le)
    unfold Tri.edge; rw [ha, hb]

end Erdos634.Draft.BeesonL83

#print axioms Erdos634.Draft.BeesonL83.maximal_wall
