import Mathlib
import Erdos634.Draft.BRPFW4L34c3
import Erdos634.Draft.BRPFW4Bridge6
import Erdos634.Draft.BRPFW4L34a

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 helper pieces c4: the frame of a side with both ends vertices of the target  (NOTE/UNAUDITED)
`frame34`: for a side `[P0, P0 + L e]` of the target with both ends vertices, the normalising isometry `g` of `frame_data` sends `P0 + s e` to `(s, 0)` (the offset `u` of `frame_data` is `0` and its length `L'` is `L`), and
gives a `SetupG` of length exactly `L`.  `baseTile_hasV`: a base tile of the typed chain is a `HasV` with a third vertex strictly above the axis.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord Erdos634.Draft.W2E1

variable {N : ℕ}

theorem vertex_axis {L ax ay : ℝ} (hL : 0 < L) (hay : 0 < ay) {x : ℝ}
    (h : mkPt x 0 ∈ Set.range (Tg L ax ay hL hay).pts) : x = 0 ∨ x = L := by
  obtain ⟨j, hj⟩ := h
  fin_cases j
  · left
    have := mkPt_inj (hj.symm.trans (Tg_pts0 hL hay)).symm
    exact this.1.symm
  · right
    have := mkPt_inj (hj.symm.trans (Tg_pts1 hL hay))
    exact this.1
  · exfalso
    have := mkPt_inj (hj.symm.trans (Tg_pts2 hL hay))
    exact hay.ne' this.2.symm

theorem frame34 (m k : ℕ) (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (D₀ : CongruentDissection N)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    {P0 e : Plane} {L : ℝ} (he : ‖e‖ = 1) (hL : 0 < L)
    (hP0 : P0 ∈ Set.range D₀.target.pts) (hP1 : P0 + L • e ∈ Set.range D₀.target.pts)
    (hnorth : ∀ y ∈ D₀.target.carrier, 0 ≤ cross e (y - P0)) :
    ∃ (D : CongruentDissection N) (g : Plane ≃ᵢ Plane) (ax ay : ℝ)
      (S : SetupG D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ))
        (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L ax ay),
      (∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m')) ∧
      (∀ s : ℝ, g (P0 + s • e) = mkPt s 0) ∧
      (∀ z : Plane, (g (P0 + z)) 1 = cross e z) ∧
      (∀ p : Plane, p ∈ Set.range D₀.target.pts → g p ∈ Set.range D.target.pts) ∧
      (∀ p : Plane, g p ∈ Set.range D.target.pts → p ∈ Set.range D₀.target.pts) := by
  have hev2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have := Erdos634.Geometry.norm_sq_coords e; rw [he] at this; linarith
  have hmem : ∀ p ∈ Set.range D₀.target.pts, p ∈ D₀.target.carrier := by
    rintro p ⟨j, rfl⟩; exact subset_convexHull ℝ _ ⟨j, rfl⟩
  obtain ⟨D, g, u, L', ax, ay, S, hD, hgl, hgc, hv1, hv2⟩ :=
    frame_data m k hm1 hmk hco D₀ hMod (U := P0) (ev := e) hev2 hL hnorth (hmem _ hP0) (hmem _ hP1)
  have hP0' := hv1 _ hP0
  have hP1' := hv1 _ hP1
  have h0 : g P0 = mkPt u 0 := by simpa using hgl 0
  have h1 : g (P0 + L • e) = mkPt (u + L) 0 := hgl L
  rw [h0, S.tgt] at hP0'
  rw [h1, S.tgt] at hP1'
  have hu := vertex_axis S.hL S.hay hP0'
  have hu2 := vertex_axis S.hL S.hay hP1'
  have hL' := S.hL
  have hu0 : u = 0 ∧ L' = L := by
    rcases hu with h | h <;> rcases hu2 with h' | h' <;> first | (exfalso; linarith) | exact ⟨by linarith, by linarith⟩
  obtain ⟨rfl, hLL⟩ := hu0
  have S' : SetupG D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ))
      (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L ax ay := by
    rw [← hLL]; exact S
  refine ⟨D, g, ax, ay, S', hD, fun s => ?_, hgc, hv1, hv2⟩
  have := hgl s
  rw [zero_add] at this; exact this

/-- a base tile is a `HasV` with its third vertex strictly above the axis -/
theorem baseTile_hasV {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay : ℝ}
    (S : SetupG D e f α β γ L ax ay) {i : Fin N} {t : Ty} {x : ℝ}
    (h : BaseTileG D (e : ℝ) (f : ℝ) i t x) :
    ∃ W : Plane, 0 < W 1 ∧ HasV D i (mkPt x 0) (mkPt (x + t.lenG (e : ℝ) (f : ℝ)) 0) W := by
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hsL, hsR⟩ := h
  have hne : ((D.tile i).pts j) 1 ≠ 0 :=
    third_not_on_line (D.tile i) hkm hkj hmj (by rw [hk, mkPt_one]) (by rw [hm, mkPt_one])
  have hpos : 0 < ((D.tile i).pts j) 1 := lt_of_le_of_ne (S.pts_mem i j).1 (Ne.symm hne)
  exact ⟨_, hpos, k, m, j, hkm, hkj, hmj, hk, hm, rfl⟩

/-- pull a `HasV` of the normalised dissection back -/
theorem hasV_pullback {D₀ D : CongruentDissection N} (g : Plane ≃ᵢ Plane)
    (hD : ∀ i m, (D.tile i).pts m = g ((D₀.tile i).pts m)) {t : Fin N} {A B C : Plane}
    (h : HasV D t (g A) (g B) (g C)) : HasV D₀ t A B C := by
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h
  rw [hD] at hk hm hj
  exact ⟨k, m, j, hkm, hkj, hmj, g.injective hk, g.injective hm, g.injective hj⟩

/-- the local angle at a vertex of a `HasV` is unchanged by the normalising isometry -/
theorem localAngle_hasV_transport {D₀ D : CongruentDissection N} (g : Plane ≃ᵢ Plane)
    (hD : ∀ i m, (D.tile i).pts m = g ((D₀.tile i).pts m)) {t : Fin N} {A B C : Plane}
    (h : HasV D₀ t A B C) : (D.tile t).localAngle (g A) = (D₀.tile t).localAngle A := by
  obtain ⟨k, m, j, -, -, -, hk, -, -⟩ := h
  have := localAngle_transport g hD t k
  rw [hD, hk] at this
  exact this

end Erdos634.Draft.BRPFW4
