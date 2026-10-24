import Erdos634.Draft.BeesonL72G

/-!
# Beeson 1206.1974 v7, Lemma 7.2, in-degree (A): orientation of the straight Side-2 sector `T` of `LinkC'` from the side `sigma`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

`side2_orient`: for `PivStrong D sigma X Y` and a fan `F` at `Y`, the Side-2 tile `T = tile i` is a sector of `F` with `Y` in the open interior of its edge `m`, and
`sigma = true` -> (`p || d`, `q || -d`), `sigma = false` -> (`p || -d`, `q || d`), `d = toV2 (X - Y)`.  (T lies on side `!sigma`; with the counterclockwise fan this fixes the order.)
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL71

namespace Erdos634.Draft.BeesonL72

variable {N : ℕ}

theorem side2_orient (D : Dissection N) {σ : Bool} {X Y : Plane} (hXY : X ≠ Y) (hP : PivStrong D σ X Y) {κ : Type} [Fintype κ]
    (F : ExtFan D Y κ) :
    ∃ (i : Fin N) (hmem : Y ∈ (D.tile i).carrier) (m : Fin 3),
      Y ∈ openSegment ℝ ((D.tile i).pts (m + 1)) ((D.tile i).pts (m + 2)) ∧
      (σ = true → Par (F.p ⟨i, hmem⟩) (toV2 (X - Y)) ∧ Par (F.q ⟨i, hmem⟩) (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2)) ∧
      (σ = false → Par (F.p ⟨i, hmem⟩) (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2) ∧ Par (F.q ⟨i, hmem⟩) (toV2 (X - Y))) := by
  obtain ⟨i, m, hside, hc1, hc2, hY⟩ := hP
  have hinj := (D.tile i).indep.injective
  have hW1 : (D.tile i).pts (m + 1) ∈ (D.tile i).carrier := subset_convexHull ℝ _ ⟨_, rfl⟩
  have hW2 : (D.tile i).pts (m + 2) ∈ (D.tile i).carrier := subset_convexHull ℝ _ ⟨_, rfl⟩
  have hYmem : Y ∈ (D.tile i).carrier := (D.tile i).convex.openSegment_subset hW1 hW2 hY
  have hne12 : (D.tile i).pts (m + 1) ≠ (D.tile i).pts (m + 2) := fun h =>
    (by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m (hinj h)
  have hW1Y : (D.tile i).pts (m + 1) ≠ Y := by
    intro h
    obtain ⟨a, b, ha, hb, hab, hv⟩ := hY
    rw [← h] at hv
    have : b • ((D.tile i).pts (m + 2) - (D.tile i).pts (m + 1)) = 0 := by
      have : a • (D.tile i).pts (m + 1) + b • (D.tile i).pts (m + 2) - (D.tile i).pts (m + 1) = 0 := by rw [hv]; simp
      have hb' : b • ((D.tile i).pts (m + 2) - (D.tile i).pts (m + 1)) = a • (D.tile i).pts (m + 1) + b • (D.tile i).pts (m + 2) - (D.tile i).pts (m + 1) := by
        have ha' : a = 1 - b := by linarith
        rw [ha']; module
      rw [hb']; exact this
    rcases smul_eq_zero.mp this with h0 | h0
    · exact hb.ne' h0
    · exact hne12 (sub_eq_zero.mp h0).symm
  have key := pi_sector D F ⟨i, hYmem⟩ hW1 hW2 hY hW1Y
  -- u = toV2 (W1 - Y) is parallel to d = toV2 (X - Y)
  have hcol : crs (toV2 (X - Y)) (toV2 ((D.tile i).pts (m + 1) - Y)) = 0 := by
    have := hc1
    unfold crX at this
    have e : toV2 (Y - X) = (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2) := by simp [toV2]
    have e2 : toV2 ((D.tile i).pts (m + 1) - X) = ((toV2 ((D.tile i).pts (m + 1) - Y)).1 + (toV2 (Y - X)).1, (toV2 ((D.tile i).pts (m + 1) - Y)).2 + (toV2 (Y - X)).2) := by
      simp [toV2]
    rw [e2] at this
    unfold crs at this ⊢
    rw [e] at this
    simp only at this ⊢
    nlinarith [this]
  have hd0 : toV2 (X - Y) ≠ 0 := toV2_ne_zero (sub_ne_zero.mpr hXY)
  have hu0 : toV2 ((D.tile i).pts (m + 1) - Y) ≠ 0 := toV2_ne_zero (sub_ne_zero.mpr hW1Y)
  set d := toV2 (X - Y) with hd
  set u := toV2 ((D.tile i).pts (m + 1) - Y) with hu
  set d := toV2 (X - Y) with hd
  set u := toV2 ((D.tile i).pts (m + 1) - Y) with hu
  have hZ := cone_dir (D.tile i) (F.hloc ⟨i, hYmem⟩) hYmem (subset_convexHull ℝ _ ⟨m, rfl⟩ : (D.tile i).pts m ∈ (D.tile i).carrier)
  have hcr := crX_eq X Y ((D.tile i).pts m)
  have hdir : (Par (F.p ⟨i, hYmem⟩) d ∧ Par (F.q ⟨i, hYmem⟩) (-d.1, -d.2)) ∨ (Par (F.p ⟨i, hYmem⟩) (-d.1, -d.2) ∧ Par (F.q ⟨i, hYmem⟩) d) := by
    rcases par_or_neg hd0 hu0 hcol with hp | hp
    · have hud : Par u d := hp.symm
      have hnn : Par (-u.1, -u.2) (-d.1, -d.2) := negPar hud
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl ⟨k1.trans hud, k2.trans hnn⟩
      · exact Or.inr ⟨k1.trans hnn, k2.trans hud⟩
    · have h1 : Par (-u.1, -u.2) d := hp.symm
      have h2 : Par u (-d.1, -d.2) := by simpa using negPar h1
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inr ⟨k1.trans h2, k2.trans h1⟩
      · exact Or.inl ⟨k1.trans h1, k2.trans h2⟩
  refine ⟨i, hYmem, m, hY, ?_, ?_⟩
  · intro hσ
    subst hσ
    rcases hdir with h | h
    · exact h
    · exfalso
      obtain ⟨c, hc, hpc⟩ := h.1.smul
      have h0 := hZ.1
      rw [hpc] at h0
      have : crs (c * (-d.1), c * (-d.2)) (toV2 ((D.tile i).pts m - Y)) = -(c * crs d (toV2 ((D.tile i).pts m - Y))) := by
        unfold crs; ring
      rw [this] at h0
      have hs : crX X Y ((D.tile i).pts m) < 0 := by simpa [OnSide] using hside
      rw [hcr] at hs
      nlinarith
  · intro hσ
    subst hσ
    rcases hdir with h | h
    · exfalso
      obtain ⟨c, hc, hpc⟩ := h.1.smul
      have h0 := hZ.1
      rw [hpc] at h0
      have : crs (c * d.1, c * d.2) (toV2 ((D.tile i).pts m - Y)) = c * crs d (toV2 ((D.tile i).pts m - Y)) := by
        unfold crs; ring
      rw [this] at h0
      have hs : 0 < crX X Y ((D.tile i).pts m) := by simpa [OnSide] using hside
      rw [hcr] at hs
      nlinarith
    · exact h

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.side2_orient
