import Erdos634.Draft.BeesonL71D
import Erdos634.Draft.BeesonFan7Types

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk E: the spoke of a tile supported by `XY` at `Y` is parallel to `X - Y`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Lean reading of printed (iii) (see BeesonL71D header for both wordings): the extension edge lies on the ray `Y + t (Y - X)`, `t > 0`; `ext_spoke_par` uses exactly this reading.

If tile `i` (a tile of the fan `F` at `V = Y`) has its edge `m` on the segment `XY` with `Y` an endpoint of that edge, then one of its two spokes
`F.p x`, `F.q x` is positively parallel to `toV2 (X - Y)` (`Par`).  This is item (1) of PROGRESS_L71.md for the PQ spoke.
-/

namespace Erdos634.Draft.BeesonL71

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem par_of_mem_segment {X Y W : Plane} (hXY : X ≠ Y) (hW : W ∈ segment ℝ X Y) (hWY : W ≠ Y) :
    Par (toV2 (W - Y)) (toV2 (X - Y)) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hW
  have hb' : b = 1 - a := by linarith
  subst hb'
  have ha0 : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso; apply hWY; rw [← h]; simp
  have hv : toV2 (X - Y) ≠ 0 := toV2_ne_zero (sub_ne_zero.mpr hXY)
  have hn : 0 < nsq (toV2 (X - Y)) := nsq_pos hv
  have e0 : (a • X + (1 - a) • Y - Y) = a • (X - Y) := by module
  rw [e0]
  have h1 : toV2 (a • (X - Y)) = (a * (toV2 (X - Y)).1, a * (toV2 (X - Y)).2) := by
    simp [toV2]
  rw [h1]
  refine ⟨?_, ?_⟩
  · unfold crs; ring
  · unfold dt; unfold nsq at hn; nlinarith

theorem supp_spoke_par (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V)
    {X : Plane} (hXV : X ≠ V) (m : Fin 3) (hs : Supp D X V x.1 m)
    (hend : (D.tile x.1).pts (m + 1) = V ∨ (D.tile x.1).pts (m + 2) = V) (hv : ∃ k, (D.tile x.1).pts k = V) :
    Par (F.p x) (toV2 (X - V)) ∨ Par (F.q x) (toV2 (X - V)) := by
  obtain ⟨k, mp, mq, hk, hmp, hmq, hpq, hp, hq, -, -⟩ := tile_sector_edges F x hv
  have hinj := (D.tile x.1).indep.injective
  have key : ∀ j j' : Fin 3, (D.tile x.1).pts j = V → (D.tile x.1).pts j' ∈ segment ℝ X V → j' ≠ j →
      Par (F.p x) (toV2 (X - V)) ∨ Par (F.q x) (toV2 (X - V)) := by
    intro j j' hj hj' hne
    have hjk : j = k := hinj (hj.trans hk.symm)
    subst hjk
    have hW : (D.tile x.1).pts j' ≠ V := fun h => hne (hinj (h.trans hk.symm))
    have hpar := par_of_mem_segment hXV hj' hW
    have h3 : ∀ a b c d : Fin 3, b ≠ a → c ≠ a → b ≠ c → d ≠ a → d = b ∨ d = c := by decide
    rcases h3 j mp mq j' hmp hmq hpq hne with rfl | rfl
    · left; rw [← hp]; exact hpar
    · right; rw [← hq]; exact hpar
  have n1 : m + 2 ≠ m + 1 := (by decide : ∀ m : Fin 3, m + 2 ≠ m + 1) m
  have n2 : m + 1 ≠ m + 2 := (by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m
  rcases hend with he | he
  · exact key (m + 1) (m + 2) he hs.2 n1
  · exact key (m + 2) (m + 1) he hs.1 n2

theorem par_ext {X Y W : Plane} (hXY : X ≠ Y) {t : ℝ} (ht : 0 < t) (hW : W = Y + t • (Y - X)) :
    Par (toV2 (W - Y)) (toV2 (Y - X)) := by
  have hv : toV2 (Y - X) ≠ 0 := toV2_ne_zero (sub_ne_zero.mpr hXY.symm)
  have hn : 0 < nsq (toV2 (Y - X)) := nsq_pos hv
  have h1 : toV2 (W - Y) = (t * (toV2 (Y - X)).1, t * (toV2 (Y - X)).2) := by
    rw [hW]; simp [toV2]
  rw [h1]
  refine ⟨?_, ?_⟩
  · unfold crs; ring
  · unfold dt; unfold nsq at hn; nlinarith

/-- The tile whose edge `m` continues `XY` beyond `V = Y` (printed (iii)) has a spoke positively parallel to `toV2 (V - X)`. -/
theorem ext_spoke_par (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V)
    {X : Plane} (hXV : X ≠ V) (m : Fin 3) (hv : ∃ k, (D.tile x.1).pts k = V)
    (hex : ((D.tile x.1).pts (m + 1) = V ∧ ∃ t : ℝ, 0 < t ∧ (D.tile x.1).pts (m + 2) = V + t • (V - X)) ∨
      ((D.tile x.1).pts (m + 2) = V ∧ ∃ t : ℝ, 0 < t ∧ (D.tile x.1).pts (m + 1) = V + t • (V - X))) :
    Par (F.p x) (toV2 (V - X)) ∨ Par (F.q x) (toV2 (V - X)) := by
  obtain ⟨k, mp, mq, hk, hmp, hmq, hpq, hp, hq, -, -⟩ := tile_sector_edges F x hv
  have hinj := (D.tile x.1).indep.injective
  have key : ∀ j j' : Fin 3, (D.tile x.1).pts j = V → j' ≠ j → ∀ t : ℝ, 0 < t →
      (D.tile x.1).pts j' = V + t • (V - X) → Par (F.p x) (toV2 (V - X)) ∨ Par (F.q x) (toV2 (V - X)) := by
    intro j j' hj hne t ht hW
    have hjk : j = k := hinj (hj.trans hk.symm)
    subst hjk
    have hpar := par_ext hXV ht hW
    have h3 : ∀ a b c d : Fin 3, b ≠ a → c ≠ a → b ≠ c → d ≠ a → d = b ∨ d = c := by decide
    rcases h3 j mp mq j' hmp hmq hpq hne with rfl | rfl
    · left; rw [← hp]; exact hpar
    · right; rw [← hq]; exact hpar
  have n1 : m + 2 ≠ m + 1 := (by decide : ∀ m : Fin 3, m + 2 ≠ m + 1) m
  have n2 : m + 1 ≠ m + 2 := (by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m
  rcases hex with ⟨he, t, ht, hW⟩ | ⟨he, t, ht, hW⟩
  · exact key (m + 1) (m + 2) he n1 t ht hW
  · exact key (m + 2) (m + 1) he n2 t ht hW

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.supp_spoke_par
#print axioms Erdos634.Draft.BeesonL71.ext_spoke_par
