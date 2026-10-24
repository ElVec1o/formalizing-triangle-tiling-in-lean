import Erdos634.Draft.BeesonIso5f
import Erdos634.Draft.BeesonRF22A
import Erdos634.Draft.BeesonRF22B

/-!
# Beeson (arXiv 1206.1974 v7), Lemma 11.9 repair: bookkeeping lemmas (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.9, 10.1), Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `walk_smul`: a left walk along `toV2 u` from `X` to `Y` has `Y - X = T u` with `T >= 0`, `T > 0` if the walk is non-empty.
* `cos_alpha`: in the model tile `c^2 = a^2 + a b` gives `2 a cos alpha = c` (so `cos alpha = m/(2k)` for `(a,c) = t (k^2, km)`).
* `two_gamma_false`: no vertex in the relative interior of a side carries two `gamma` corners of different tiles (the chain at the vertex has `#alpha + 2 #gamma = 3`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem walk_smul {D : RegionDissection N} {u : Plane} {X Y : Plane} {L : List (Fin N × Plane × Plane)}
    (W : WalkT D (toV2 u) X Y L) : ∃ T : ℝ, 0 ≤ T ∧ Y - X = T • u ∧ (L ≠ [] → 0 < T) := by
  obtain ⟨T, hT, hTe, hpos⟩ := walkT_progress W
  refine ⟨T, hT, ?_, hpos⟩
  apply toV2_inj'
  rw [hTe]
  unfold toV2
  ext <;> simp

theorem cos_alpha (C : CongruentRegionDissection N) (hrel : slen C 2 ^ 2 = slen C 0 ^ 2 + slen C 0 * slen C 1) :
    2 * slen C 0 * Real.cos (C.model.angleAt 0) = slen C 2 := by
  have h := EuclideanGeometry.law_cos (C.model.pts 1) (C.model.pts 0) (C.model.pts 2)
  have hang : EuclideanGeometry.angle (V := Plane) (C.model.pts 1) (C.model.pts 0) (C.model.pts 2) = C.model.angleAt 0 := rfl
  rw [hang] at h
  have e0 : dist (C.model.pts 1) (C.model.pts 2) = slen C 0 := rfl
  have e1 : dist (C.model.pts 1) (C.model.pts 0) = slen C 2 := by
    unfold slen; rw [dist_comm]; congr 1
  have e2 : dist (C.model.pts 2) (C.model.pts 0) = slen C 1 := rfl
  rw [e0, e1, e2] at h
  have hb : 0 < slen C 1 := slen_pos C 1
  have hc : 0 < slen C 2 := slen_pos C 2
  have ha : 0 < slen C 0 := slen_pos C 0
  have h2 : 2 * slen C 2 * Real.cos (C.model.angleAt 0) = slen C 0 + slen C 1 := by
    have : slen C 1 * (2 * slen C 2 * Real.cos (C.model.angleAt 0) - (slen C 0 + slen C 1)) = 0 := by nlinarith [h]
    have := (mul_eq_zero.mp this).resolve_left hb.ne'
    linarith
  have : slen C 2 * (2 * slen C 0 * Real.cos (C.model.angleAt 0) - slen C 2) = 0 := by nlinarith [h2, hrel]
  have := (mul_eq_zero.mp this).resolve_left hc.ne'
  linarith

theorem two_gamma_false (C : CongruentRegionDissection N) [HasFansC C.toRegionDissection] (P : ConvPoly M) (hreg : C.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, C.model.angleAt (idx i v) = (C.tile i).angleAt v)
    (hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0) (hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0)
    (hα : ¬ ∃ r : ℚ, C.model.angleAt 0 = (r : ℝ) * Real.pi)
    (i : Fin M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {E : Plane} (hE : E = (1 - t) • P.v i + t • P.v (i + 1))
    {i1 i2 : Fin N} (hne : i1 ≠ i2) {k1 k2 : Fin 3} (h1 : (C.tile i1).pts k1 = E) (h2 : (C.tile i2).pts k2 = E)
    (l1 : idx i1 k1 = 2) (l2 : idx i2 k2 = 2) : False := by
  obtain ⟨pT, -, ⟨Ch⟩⟩ := chain_at C.toRegionDissection P hreg i ht0 ht1 hE ⟨i1, k1, h1⟩
  obtain ⟨l, kc, hl, hc1, hc02, hL⟩ := chain_counts C idx hidxA hβ hγ hα Ch
  have m1 : E ∈ (C.tile i1).carrier := h1 ▸ subset_convexHull ℝ _ ⟨k1, rfl⟩
  have m2 : E ∈ (C.tile i2).carrier := h2 ▸ subset_convexHull ℝ _ ⟨k2, rfl⟩
  obtain ⟨j1, hj1a, hj1b, hj1c⟩ := Ch.hsurj ⟨i1, m1⟩
  obtain ⟨j2, hj2a, hj2b, hj2c⟩ := Ch.hsurj ⟨i2, m2⟩
  have hj : j1 ≠ j2 := by
    intro h; subst h
    have := congrArg Subtype.val (hj1c.symm.trans hj2c)
    exact hne this
  have lab : ∀ (j : ℕ) (ha : 1 ≤ j) (hb : j < Ch.L) (i0 : Fin N) (k0 : Fin 3), (Ch.c j).1 = i0 → (C.tile i0).pts k0 = E → l j = idx i0 k0 := by
    intro j ha hb i0 k0 hi hk
    obtain ⟨hp, hq⟩ := hl j ha hb
    subst hi
    have : kc j = k0 := (C.tile (Ch.c j).1).indep.injective (hp.trans hk.symm)
    rw [← this]; exact hq.symm
  have e1 : l j1 = 2 := by
    rw [lab j1 hj1a hj1b i1 k1 (by rw [hj1c]) h1, l1]
  have e2 : l j2 = 2 := by
    rw [lab j2 hj2a hj2b i2 k2 (by rw [hj2c]) h2, l2]
  have hsub : ({j1, j2} : Finset ℕ) ⊆ (Finset.Ico 1 Ch.L).filter (fun j => l j = 2) := by
    intro j hj'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
    simp only [Finset.mem_filter, Finset.mem_Ico]
    rcases hj' with rfl | rfl
    · exact ⟨⟨hj1a, hj1b⟩, e1⟩
    · exact ⟨⟨hj2a, hj2b⟩, e2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hj] at this
  omega

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.walk_smul
#print axioms Erdos634.Draft.LaczFormal.RG.cos_alpha
#print axioms Erdos634.Draft.LaczFormal.RG.two_gamma_false
