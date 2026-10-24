import Erdos634.Draft.BeesonFan7Labels
import Erdos634.Draft.BeesonFan7Types
import Erdos634.Draft.BeesonMap22a

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk C: a non-right tile at `V` has exactly one `c` edge among its two spokes

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1 proof: "each has a c edge ending at Q"), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Convention-free: `k0` is the model index of the corner, `c` the hypotenuse length (a length of one of the two model edges at `k0`, different
from the other).  A tile `x` of the fan `F` at `V` whose local angle at `V` is `mA D k0` has `V` as a vertex, and exactly one of its spokes
`F.p x`, `F.q x` has `nsq = c^2`, that is carries the `c` edge.  Hypotheses: the model angles are `hinj`-distinct at `k0` (true for the
alpha/beta corners when the three model angles are pairwise distinct) and the two model edges at `k0` have different lengths.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem xor_c (a b d1 d2 c : ℝ) (hne : a ≠ b) (hc : a = c ∨ b = c) (h : (d1 = a ∧ d2 = b) ∨ (d1 = b ∧ d2 = a)) :
    (d1 = c ∧ d2 ≠ c) ∨ (d2 = c ∧ d1 ≠ c) := by
  grind

theorem tile_one_c_spoke (D : CongruentDissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (x : AtV D.toDissection V) (hv : ∃ k, (D.tile x.1).pts k = V) (k0 : Fin 3) (hinj : ∀ k, mA D k = mA D k0 → k = k0)
    (hang : (D.tile x.1).localAngle V = mA D k0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : dist (D.model.pts k0) (D.model.pts (k0 + 1)) = c ∨ dist (D.model.pts k0) (D.model.pts (k0 + 2)) = c)
    (hne : dist (D.model.pts k0) (D.model.pts (k0 + 1)) ≠ dist (D.model.pts k0) (D.model.pts (k0 + 2))) :
    (nsq (F.p x) = c ^ 2 ∧ nsq (F.q x) ≠ c ^ 2) ∨ (nsq (F.q x) = c ^ 2 ∧ nsq (F.p x) ≠ c ^ 2) := by
  obtain ⟨k, mp, mq, hk, hmp, hmq, hpq, -, -, hnp, hnq⟩ := tile_sector_edges F x hv
  have hang' : (D.tile x.1).localAngle ((D.tile x.1).pts k) = mA D k0 := by rw [hk]; exact hang
  have hve := vertex_edges D x.1 k k0 hinj hang'
  have hsq : ∀ d : ℝ, 0 ≤ d → (d ^ 2 = c ^ 2 ↔ d = c) := fun d hd => by
    constructor
    · intro h; nlinarith [sq_nonneg (d - c), sq_nonneg (d + c)]
    · rintro rfl; rfl
  have e1 : dist ((D.tile x.1).pts (k + 1)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 1)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have e2 : dist ((D.tile x.1).pts (k + 2)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 2)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have hmq' : (mp = k + 1 ∧ mq = k + 2) ∨ (mp = k + 2 ∧ mq = k + 1) := fin3_pair _ _ _ hmp hmq hpq
  rw [hnp, hnq]
  have key := xor_c _ _ _ _ c hne hc (show _ ∨ _ from hve)
  have hs1 := hsq (dist ((D.tile x.1).pts (k + 1)) V) dist_nonneg
  have hs2 := hsq (dist ((D.tile x.1).pts (k + 2)) V) dist_nonneg
  rw [e1] at hs1; rw [e2] at hs2
  rcases hmq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e1, e2]; simpa only [ne_eq, hs1, hs2] using key
  · rw [e1, e2]; simpa only [ne_eq, hs1, hs2] using key.symm

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.tile_one_c_spoke
