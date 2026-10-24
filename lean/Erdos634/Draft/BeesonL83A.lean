import Erdos634.Draft.BeesonL82H

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP O3a: `LinkCPrint` (clause (ii) as printed) and the far ray edge lemma

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`LinkC'` clause (ii) requires a far tile *supported by* `XY` (both endpoints of its edge in `[X,Y]`).  The printed Def. 6.1 (ii) says only "the first tile with a vertex at `X` does
not have its `a` edge on `XY`".  `LinkCPrint` replaces (ii) by: some Side-2 tile has an edge on the ray from `X` towards `Y`, starting at `X` (no containment in `[X,Y]`), and no such tile edge is a
`c` edge.  All other clauses are those of `LinkC'` (including `PivStrong`).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL81 Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77
  Erdos634.Draft.BeesonL82

namespace Erdos634.Draft.BeesonL83

variable {N : ℕ}

/-- Edge `m` of tile `i` starts at `X` and runs along the open ray from `X` through `Y` (any positive length). -/
def RayEdge (D : Dissection N) (X Y : Plane) (i : Fin N) (m : Fin 3) : Prop :=
  ((D.tile i).pts (m + 1) = X ∧ ∃ t : ℝ, 0 < t ∧ (D.tile i).pts (m + 2) = X + t • (Y - X)) ∨
  ((D.tile i).pts (m + 2) = X ∧ ∃ t : ℝ, 0 < t ∧ (D.tile i).pts (m + 1) = X + t • (Y - X))

/-- `LinkC'` with clause (ii) as printed. -/
def LinkCPrint (D : Dissection N) (c : ℝ) (X Y : Plane) : Prop :=
  InternalSeg D X Y ∧ LeftMax D X Y ∧ ∃ σ : Bool,
    (∃ i m, Supp D X Y i m ∧ OnSide D σ X Y i m ∧ ((D.tile i).pts (m + 1) = X ∨ (D.tile i).pts (m + 2) = X)) ∧
    (∃ i m, Supp D X Y i m ∧ OnSide D σ X Y i m ∧ ((D.tile i).pts (m + 1) = Y ∨ (D.tile i).pts (m + 2) = Y)) ∧
    (∀ i m, Supp D X Y i m → OnSide D σ X Y i m → CEdge D c i m) ∧
    -- (ii) printed: the first Side-2 tile at X has its edge along XY, and it is not a c edge
    (∃ i m, OnSide D (!σ) X Y i m ∧ RayEdge D X Y i m) ∧
    (∀ i m, OnSide D (!σ) X Y i m → RayEdge D X Y i m → ¬ CEdge D c i m) ∧
    (∃ i m, OnSide D σ X Y i m ∧ ¬ CEdge D c i m ∧
      (((D.tile i).pts (m + 1) = Y ∧ ∃ t : ℝ, 0 < t ∧ (D.tile i).pts (m + 2) = Y + t • (Y - X)) ∨
       ((D.tile i).pts (m + 2) = Y ∧ ∃ t : ℝ, 0 < t ∧ (D.tile i).pts (m + 1) = Y + t • (Y - X)))) ∧
    (∀ i m, Supp D X Y i m → OnSide D (!σ) X Y i m → ¬ IsVertOf D Y i) ∧
    PivStrong D σ X Y

theorem cross_ray_zero (Q Y : Plane) (t : ℝ) : cross (Y - Q) (Q + t • (Y - Q) - Q) = 0 := by
  simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

theorem cross_self_zero (Q Y : Plane) : cross (Y - Q) (Q - Q) = 0 := by
  simp [cross]

/-- A far tile with an edge along the ray from `Q` (not necessarily inside `[Q,R]`) has that edge in the far chain. -/
theorem far_ray_chain (D : Dissection N) {Q Y : Plane} {ρ : ℝ} (hρ : 0 < ρ) (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ)
    (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) (heps : eps = 1 ∨ eps = -1) {i : Fin N} {m : Fin 3}
    (hO : OnSide D (!decide (eps = -1)) Q (Q + ρ • (Y - Q)) i m) (hR : RayEdge D Q Y i m) :
    (i, m + 1) ∈ D.lineChain (-g) (-g0) := by
  have heps' : -eps = 1 ∨ -eps = -1 := by rcases heps with rfl | rfl <;> norm_num
  have hdn := decide_neg_eq eps heps
  rw [← hdn] at hO
  have hs := sign_of_onSide D hρ (-eps) heps' hO
  have hgf' := hgf_neg g g0 eps hgf
  have hzero : (-g) ((D.tile i).pts (m + 1)) = -g0 ∧ (-g) ((D.tile i).pts (m + 2)) = -g0 := by
    rcases hR with ⟨h1, t, -, h2⟩ | ⟨h1, t, -, h2⟩
    · rw [hgf' _, hgf' _, h1, h2, cross_self_zero, cross_ray_zero]; constructor <;> ring
    · rw [hgf' _, hgf' _, h1, h2, cross_self_zero, cross_ray_zero]; constructor <;> ring
  rw [Dissection.mem_lineChain]
  refine ⟨hzero.1, ?_, ?_⟩
  · show (-g) ((D.tile i).pts (m + 1 + 1)) = -g0
    rw [fin3_c]; exact hzero.2
  · intro j
    have h : ∀ j m : Fin 3, j = m ∨ j = m + 1 ∨ j = m + 2 := by decide
    rcases h j m with rfl | rfl | rfl
    · rw [hgf']; linarith
    · exact hzero.1.le
    · exact hzero.2.le

end Erdos634.Draft.BeesonL83

#print axioms Erdos634.Draft.BeesonL83.far_ray_chain
