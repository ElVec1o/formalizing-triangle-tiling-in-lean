import Erdos634.Draft.BeesonL85L
import Erdos634.Draft.BeesonL85H
import Erdos634.Draft.BeesonFan9Bridge
import Erdos634.Draft.BeesonFanLemma12

/-!
# Beeson 1206.1974 v7, Cor. 7.3 boundary analogue, BM-L75, STEP B3: two adjacent side edges of different type

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2, Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`adjacent_diff`: if side `k` of the target carries a tile edge of length `c` and a tile edge of length `!= c`, then (sorted chain of `side_chain_data`, discrete IVT `ivt_adj`) there is a point `V`
in the relative interior of the side (frontier, not a corner: `coord m V = 0`, the other coordinates positive, `m = k + 2`), a linear functional `g` ordering the line, and two tile edges `e1`, `e2` of the
side that end at `V`, `e1` on the side `g < g V`, `e2` on the side `g > g V`, exactly one of them of length `c`.
-/

open Erdos634.Geometry Erdos634.SideWall Erdos634.Draft.BeesonFan9 Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonL86

variable {N : ℕ}

theorem ivt_adj (n : ℕ) (f : ℕ → Prop) (h1 : ∃ a, a < n ∧ f a) (h2 : ∃ b, b < n ∧ ¬ f b) :
    ∃ t, t + 1 < n ∧ ((f t ∧ ¬ f (t + 1)) ∨ (¬ f t ∧ f (t + 1))) := by
  by_contra hcon
  have hstep : ∀ t, t + 1 < n → (f t ↔ f (t + 1)) := by
    intro t ht
    by_cases a : f t <;> by_cases b : f (t + 1)
    · exact ⟨fun _ => b, fun _ => a⟩
    · exact absurd ⟨t, ht, Or.inl ⟨a, b⟩⟩ hcon
    · exact absurd ⟨t, ht, Or.inr ⟨a, b⟩⟩ hcon
    · exact ⟨fun h => absurd h a, fun h => absurd h b⟩
  have hall : ∀ s, s < n → (f s ↔ f 0) := by
    intro s
    induction s with
    | zero => intro _; exact Iff.rfl
    | succ s ih => intro hs; exact (hstep s hs).symm.trans (ih (by omega))
  obtain ⟨a, ha, fa⟩ := h1
  obtain ⟨b, hb, nfb⟩ := h2
  exact nfb ((hall b hb).mpr ((hall a ha).mp fa))

theorem wall_coord_zero (D : CongruentDissection N) (k : Fin 3) {y : Plane} (hy : wallFun D.target k y = 0) :
    D.target.basis.coord (k + 2) y = 0 := by
  simpa only [wallFun, AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hy

theorem adjacent_diff (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (c : ℝ)
    (h1 : ∃ e, OnSide D k e ∧ elen D e = c) (h2 : ∃ e, OnSide D k e ∧ elen D e ≠ c) :
    ∃ (V : Plane) (m : Fin 3) (e1 e2 : Fin N × Fin 3) (g : Plane →ₗ[ℝ] ℝ),
      V ∈ frontier D.target.carrier ∧ D.target.basis.coord m V = 0 ∧ (∀ j, j ≠ m → 0 < D.target.basis.coord j V) ∧
      D.target.basis.coord m ((D.tile e1.1).pts e1.2) = 0 ∧ D.target.basis.coord m ((D.tile e1.1).pts (e1.2 + 1)) = 0 ∧
      D.target.basis.coord m ((D.tile e2.1).pts e2.2) = 0 ∧ D.target.basis.coord m ((D.tile e2.1).pts (e2.2 + 1)) = 0 ∧
      (((D.tile e1.1).pts e1.2 = V ∧ g ((D.tile e1.1).pts (e1.2 + 1)) < g V) ∨
        ((D.tile e1.1).pts (e1.2 + 1) = V ∧ g ((D.tile e1.1).pts e1.2) < g V)) ∧
      (((D.tile e2.1).pts e2.2 = V ∧ g V < g ((D.tile e2.1).pts (e2.2 + 1))) ∨
        ((D.tile e2.1).pts (e2.2 + 1) = V ∧ g V < g ((D.tile e2.1).pts e2.2))) ∧
      ((elen D e1 = c ∧ elen D e2 ≠ c) ∨ (elen D e1 ≠ c ∧ elen D e2 = c)) := by
  classical
  obtain ⟨n, E, p, hn0, hp0, hpn, hWE, hends, hτ, hsurj, hint, ⟨g, hg, hker⟩, hthird⟩ :=
    Erdos634.BeesonFan6.side_chain_data hN D k
  obtain ⟨e, he, hec⟩ := h1
  obtain ⟨e', he', hec'⟩ := h2
  obtain ⟨t1, ht1⟩ := hsurj e.1 e.2 he.1 he.2
  obtain ⟨t2, ht2⟩ := hsurj e'.1 e'.2 he'.1 he'.2
  set f : ℕ → Prop := fun t => ∃ h : t < n, elen D (E ⟨t, h⟩) = c with hf
  have f1 : ∃ a, a < n ∧ f a := ⟨t1.val, t1.isLt, t1.isLt, by
    have : (⟨t1.val, t1.isLt⟩ : Fin n) = t1 := Fin.eta t1 _
    rw [this, ht1]; exact hec⟩
  have f2 : ∃ b, b < n ∧ ¬ f b := ⟨t2.val, t2.isLt, by
    rintro ⟨h, hh⟩
    have : (⟨t2.val, h⟩ : Fin n) = t2 := Fin.eta t2 _
    rw [this, ht2] at hh
    exact hec' hh⟩
  obtain ⟨t, htn, hxor⟩ := ivt_adj n f f1 f2
  obtain ⟨a0, ha0⟩ : ∃ a : Fin n, a.val = t := ⟨⟨t, by omega⟩, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a : Fin n, a.val = t + 1 := ⟨⟨t + 1, htn⟩, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ q : Fin (n + 1), q.val = t := ⟨⟨t, by omega⟩, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q : Fin (n + 1), q.val = t + 1 := ⟨⟨t + 1, by omega⟩, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q : Fin (n + 1), q.val = t + 2 := ⟨⟨t + 2, by omega⟩, rfl⟩
  have c0 : a0.castSucc = q0 := Fin.ext (by simp [ha0, hq0])
  have c1 : a0.succ = q1 := Fin.ext (by simp [ha0, hq1])
  have c2 : a1.castSucc = q1 := Fin.ext (by simp [ha1, hq1])
  have c3 : a1.succ = q2 := Fin.ext (by simp [ha1, hq2])
  have g01 : g (p q0) < g (p q1) := hg (Fin.lt_def.mpr (by omega))
  have g12 : g (p q1) < g (p q2) := hg (Fin.lt_def.mpr (by omega))
  obtain ⟨hfr, hnv⟩ := hint q1 (by omega) (by omega)
  obtain ⟨m', hm'0, hm'pos⟩ := frontier_edge_coords D.target hfr hnv
  have hW0 := hWE a0
  have hVwall : wallFun D.target k (p q1) = 0 := by
    rcases hends a0 with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · rw [c1] at x2; rw [← x2]; exact hW0.2
    · rw [c1] at x1; rw [← x1]; exact hW0.1
  have hm : m' = k + 2 := by
    by_contra hne
    have := hm'pos (k + 2) (Ne.symm hne)
    rw [wall_coord_zero D k hVwall] at this
    exact lt_irrefl _ this
  have hxe : ∀ b : Fin n, wallFun D.target k ((D.tile (E b).1).pts (E b).2) = 0 ∧
      wallFun D.target k ((D.tile (E b).1).pts ((E b).2 + 1)) = 0 := hWE
  refine ⟨p q1, k + 2, E a0, E a1, g, hfr, by rw [← hm]; exact hm'0, fun j hj => hm'pos j (by rw [hm]; exact hj), wall_coord_zero D k (hxe a0).1, wall_coord_zero D k (hxe a0).2,
    wall_coord_zero D k (hxe a1).1, wall_coord_zero D k (hxe a1).2, ?_, ?_, ?_⟩
  · rcases hends a0 with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · rw [c0] at x1; rw [c1] at x2
      exact Or.inr ⟨x2, by rw [x1]; exact g01⟩
    · rw [c1] at x1; rw [c0] at x2
      exact Or.inl ⟨x1, by rw [x2]; exact g01⟩
  · rcases hends a1 with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · rw [c2] at x1; rw [c3] at x2
      exact Or.inl ⟨x1, by rw [x2]; exact g12⟩
    · rw [c3] at x1; rw [c2] at x2
      exact Or.inr ⟨x2, by rw [x1]; exact g12⟩
  · have ea0 : ∀ h : t < n, (⟨t, h⟩ : Fin n) = a0 := fun h => Fin.ext ha0.symm
    have ea1 : ∀ h : t + 1 < n, (⟨t + 1, h⟩ : Fin n) = a1 := fun h => Fin.ext ha1.symm
    have hf0 : f t ↔ elen D (E a0) = c := by
      constructor
      · rintro ⟨h, hh⟩; rwa [ea0 h] at hh
      · intro hh; exact ⟨by omega, by rw [ea0]; exact hh⟩
    have hf1 : f (t + 1) ↔ elen D (E a1) = c := by
      constructor
      · rintro ⟨h, hh⟩; rwa [ea1 h] at hh
      · intro hh; exact ⟨htn, by rw [ea1]; exact hh⟩
    rcases hxor with ⟨x0, x1⟩ | ⟨x0, x1⟩
    · exact Or.inl ⟨hf0.mp x0, fun h => x1 (hf1.mpr h)⟩
    · exact Or.inr ⟨fun h => x0 (hf0.mpr h), hf1.mp x1⟩

end Erdos634.Draft.BeesonL86

#print axioms Erdos634.Draft.BeesonL86.ivt_adj
#print axioms Erdos634.Draft.BeesonL86.adjacent_diff
