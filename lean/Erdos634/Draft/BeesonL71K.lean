import Erdos634.Draft.BeesonL71J

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk K: spoke-length pattern of a vertex tile of the fan

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`vertex_pattern`: for the right-tile model (`kR`, `c` = hypotenuse, `alpha <> beta`; the case `alpha = beta` is covered by `BeesonL71O.vertex_pattern_iso`), a tile `x` of the fan at `V`, vertex at `V`, local angle
`mA D g`: if `g = kR` neither spoke has `nsq = c^2` (both are legs); otherwise exactly one does.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonL71

variable {N : ℕ}

theorem right_spokes_lt (D : CongruentDissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (x : AtV D.toDissection V) (hv : ∃ k, (D.tile x.1).pts k = V) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hαβ : mA D (kR + 1) ≠ mA D (kR + 2)) (hang : (D.tile x.1).localAngle V = mA D kR) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) :
    nsq (F.p x) < c ^ 2 ∧ nsq (F.q x) < c ^ 2 := by
  obtain ⟨-, -, hinjR, hl1, hl2⟩ := model_facts D kR hR hαβ
  obtain ⟨k, mp, mq, hk, hmp, hmq, hpq, -, -, hnp, hnq⟩ := tile_sector_edges F x hv
  have hang' : (D.tile x.1).localAngle ((D.tile x.1).pts k) = mA D kR := by rw [hk]; exact hang
  have hve := vertex_edges D x.1 k kR hinjR hang'
  have e1 : dist ((D.tile x.1).pts (k + 1)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 1)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have e2 : dist ((D.tile x.1).pts (k + 2)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 2)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  have hlt : ∀ d : ℝ, 0 ≤ d → d < c → d ^ 2 < c ^ 2 := fun d hd h => by nlinarith
  have hmq' : (mp = k + 1 ∧ mq = k + 2) ∨ (mp = k + 2 ∧ mq = k + 1) := fin3_pair _ _ _ hmp hmq hpq
  rw [hnp, hnq]
  rw [← hc] at hl1 hl2
  rcases hmq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e1, e2] <;> rcases hve with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] <;> exact ⟨hlt _ dist_nonneg (by first | assumption | (rw [dist_comm]; assumption)),
      hlt _ dist_nonneg (by first | assumption | (rw [dist_comm]; assumption))⟩

theorem vertex_pattern (D : CongruentDissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (x : AtV D.toDissection V) (hv : ∃ k, (D.tile x.1).pts k = V) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hαβ : mA D (kR + 1) ≠ mA D (kR + 2)) (g : Fin 3) (hang : (D.tile x.1).localAngle V = mA D g) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) :
    (g = kR → nsq (F.p x) ≠ c ^ 2 ∧ nsq (F.q x) ≠ c ^ 2) ∧
    (g ≠ kR → (nsq (F.p x) = c ^ 2 ∧ nsq (F.q x) ≠ c ^ 2) ∨ (nsq (F.q x) = c ^ 2 ∧ nsq (F.p x) ≠ c ^ 2)) := by
  obtain ⟨hi1, hi2, -, hl1, hl2⟩ := model_facts D kR hR hαβ
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  have hg3 : g = kR ∨ g = kR + 1 ∨ g = kR + 2 :=
    (by decide : ∀ g kR : Fin 3, g = kR ∨ g = kR + 1 ∨ g = kR + 2) g kR
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · subst hg
    obtain ⟨a, b⟩ := right_spokes_lt D F x hv g hR hαβ hang hc
    exact ⟨a.ne, b.ne⟩
  · rcases hg3 with h | rfl | rfl
    · exact absurd h hg
    · -- g = kR + 1 : edges to kR + 2 (hypotenuse) and kR + 1 + 2 = kR (leg)
      have e : kR + 1 + 1 = kR + 2 := by rw [add_assoc]; rfl
      have e' : kR + 1 + 2 = kR := by
        have : ∀ k : Fin 3, k + 1 + 2 = k := by decide
        exact this kR
      refine tile_one_c_spoke D F x hv (kR + 1) hi1 hang hc0 ?_ ?_
      · left; rw [e, hc]
      · rw [e, e']
        intro h
        rw [dist_comm (D.model.pts (kR + 1)) (D.model.pts kR)] at h
        rw [← hc] at hl1
        linarith
    · have e : kR + 2 + 1 = kR := by
        have : ∀ k : Fin 3, k + 2 + 1 = k := by decide
        exact this kR
      have e' : kR + 2 + 2 = kR + 1 := by
        have : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
        exact this kR
      refine tile_one_c_spoke D F x hv (kR + 2) hi2 hang hc0 ?_ ?_
      · right; rw [e', hc, dist_comm]
      · rw [e, e']
        intro h
        rw [dist_comm (D.model.pts (kR + 2)) (D.model.pts kR), dist_comm (D.model.pts (kR + 2)) (D.model.pts (kR + 1))] at h
        rw [← hc] at hl2
        linarith

end Erdos634.Draft.BeesonL71
