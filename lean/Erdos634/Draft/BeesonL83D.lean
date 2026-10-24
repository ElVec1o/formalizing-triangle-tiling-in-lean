import Erdos634.Draft.BeesonL83C

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP O1b: from two tile edges on a ray to a `LinkCPrint`  (`link_of_rays`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`link_of_rays`: at an interior vertex `Q` suppose two tiles have an edge from `Q` along the same direction `d`, on opposite sides, the near one a `c` edge, the far one not,
and `NoRelation`.  Then the maximal wall along `d` (`maximal_wall`) exists, and `link_of_wall_print` gives `R` with `LinkCPrint Q R`.  Hypothesis `hLM`: no internal segment passes through `Q`
along the line `Q + x d` (left-maximality); see `NOTES.md` obstruction (O2).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL81 Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77
  Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.Draft.BeesonL82

namespace Erdos634.Draft.BeesonL83

variable {N : ℕ}

theorem line_val {Q Y d : Plane} {t : ℝ} (hYd : Y - Q = t • d) {g : Plane →ₗ[ℝ] ℝ} {g0 eps : ℝ}
    (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) (x : ℝ) : g (Q + x • d) = g0 := by
  rw [hgf, hYd, add_sub_cancel_left, cross_smul_left, cross_smul_right, cross_self]; ring

theorem ray_chain (D : Dissection N) {Q Y d : Plane} {t : ℝ} (ht : 0 < t) (hYd : Y - Q = t • d)
    {g : Plane →ₗ[ℝ] ℝ} {g0 eps : ℝ} (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q))
    {i : Fin N} {m : Fin 3} {s : ℝ}
    (a : ((D.tile i).pts m = Q ∧ (D.tile i).pts (m + 1) = Q + s • d) ∨
         ((D.tile i).pts (m + 1) = Q ∧ (D.tile i).pts m = Q + s • d))
    (tN : eps * cross d ((D.tile i).pts (m + 2) - Q) < 0) : (i, m) ∈ D.lineChain g g0 := by
  have hl := line_val hYd hgf
  have h0 : g Q = g0 := by simpa using hl 0
  have hs : g (Q + s • d) = g0 := hl s
  have h3 : g ((D.tile i).pts (m + 2)) ≤ g0 := by
    rw [hgf, hYd, cross_smul_left]
    have : eps * (t * cross d ((D.tile i).pts (m + 2) - Q)) = t * (eps * cross d ((D.tile i).pts (m + 2) - Q)) := by ring
    rw [this]
    nlinarith [mul_neg_of_pos_of_neg ht tN]
  have hall0 : ∀ j m : Fin 3, j = m ∨ j = m + 1 ∨ j = m + 2 := by decide
  have hall := fun j => hall0 j m
  rw [Dissection.mem_lineChain]
  rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨by simpa [h1] using h0, by simpa [h2] using hs, ?_⟩
    intro j
    rcases hall j with rfl | rfl | rfl
    · rw [h1, h0]
    · rw [h2, hs]
    · exact h3
  · refine ⟨by simpa [h1, h2] using hs, by simpa [h1] using h0, ?_⟩
    intro j
    rcases hall j with rfl | rfl | rfl
    · rw [h2, hs]
    · rw [h1, h0]
    · exact h3

theorem no_straddle_chain (D : Dissection N) {Q Y d : Plane} {t : ℝ} (hd : d ≠ 0) (ht : 0 < t) (hYd : Y - Q = t • d)
    (hno' : ∀ (i : Fin N) (m : Fin 3) (a b : ℝ), (D.tile i).pts m = Q + a • d → (D.tile i).pts (m + 1) = Q + b • d →
        Q + t • d ∉ openSegment ℝ ((D.tile i).pts m) ((D.tile i).pts (m + 1)))
    {g : Plane →ₗ[ℝ] ℝ} {g0 eps : ℝ} (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) (heps : eps = 1 ∨ eps = -1)
    {e : Fin N × Fin 3} (he : e ∈ D.lineChain g g0) :
    Y ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
  obtain ⟨h1, h2, -⟩ := Dissection.mem_lineChain.mp he
  have hv : Y - Q ≠ 0 := by
    rw [hYd]; exact smul_ne_zero ht.ne' hd
  have hpar : ∀ p, g p = g0 → ∃ a : ℝ, p = Q + a • d := by
    intro p hp
    have hc := cross_zero_of_val hgf heps hp
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, p = Q + σ • (Y - Q) := ⟨_, pt_eq hv hc⟩
    exact ⟨σ * t, hσ.trans (by rw [hYd, smul_smul])⟩
  obtain ⟨a, ha⟩ := hpar _ h1
  obtain ⟨b, hb⟩ := hpar _ h2
  have hYe : Y = Q + t • d := by rw [← hYd]; abel
  rw [hYe]
  exact hno' e.1 e.2 a b ha hb

end Erdos634.Draft.BeesonL83

#print axioms Erdos634.Draft.BeesonL83.ray_chain
#print axioms Erdos634.Draft.BeesonL83.no_straddle_chain
