import Erdos634.Draft.BeesonL72J
import Erdos634.Draft.BeesonL72K
import Erdos634.Draft.BeesonL71N

/-!
# Beeson 1206.1974 v7, Lemma 7.2, in-degree: the spoke data of a `LinkC'` link in a fan at its end `Q`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

`link_interior`: the end `Y` of a `LinkC` link is an interior point of the target.
`link_spokes`: for a `LinkC'` link `XY` of a `CongruentDissection` with `c >= 0` and any fan `F` at `Y`, there are a side `sigma` and sectors `Delta` (tile supported by `XY`
at `Y`, with a `c` edge), `E` (the extension tile, NOT a `c` edge) and `T` (the straight Side-2 sector) with the `p`/`q` spokes along `d = X - Y` and `nd = -d`
fixed by `sigma`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonL71

namespace Erdos634.Draft.BeesonL72

variable {N : ℕ}

theorem link_interior {D : Dissection N} {c : ℝ} {X Y : Plane} (hL : LinkC D c X Y) : Y ∈ interior D.target.carrier := by
  obtain ⟨⟨hXY, -, -, -, hopen⟩, -, σ, -, -, -, -, -, ⟨iE, mE, -, -, hex⟩, -⟩ := hL
  rcases hex with ⟨-, t, ht, hW⟩ | ⟨-, t, ht, hW⟩
  · refine interior_of_link hXY hopen ht (W := (D.tile iE).pts (mE + 2)) hW ?_
    rw [← D.covers]
    exact Set.mem_iUnion.mpr ⟨iE, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
  · refine interior_of_link hXY hopen ht (W := (D.tile iE).pts (mE + 1)) hW ?_
    rw [← D.covers]
    exact Set.mem_iUnion.mpr ⟨iE, subset_convexHull ℝ _ ⟨_, rfl⟩⟩

theorem sq_ne_of_ne {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (h : d ≠ c) : d ^ 2 ≠ c ^ 2 := by
  intro h2
  apply h
  nlinarith [sq_nonneg (d - c), sq_nonneg (d + c)]

theorem link_spokes (D : CongruentDissection N) {c : ℝ} (hc0 : 0 ≤ c) {X Y : Plane} (hL : LinkC' D.toDissection c X Y)
    {κ : Type} [Fintype κ] (F : ExtFan D.toDissection Y κ) :
    ∃ (σ : Bool) (Δ E T : AtV D.toDissection Y),
      (∃ k, (D.tile Δ.1).pts k = Y) ∧ (∃ k, (D.tile E.1).pts k = Y) ∧
      (∃ m, Y ∈ openSegment ℝ ((D.tile T.1).pts (m + 1)) ((D.tile T.1).pts (m + 2))) ∧
      (σ = true → Par (F.q Δ) (toV2 (X - Y)) ∧ nsq (F.q Δ) = c ^ 2 ∧ Par (F.p E) (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2) ∧
        nsq (F.p E) ≠ c ^ 2 ∧ Par (F.p T) (toV2 (X - Y)) ∧ Par (F.q T) (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2)) ∧
      (σ = false → Par (F.p Δ) (toV2 (X - Y)) ∧ nsq (F.p Δ) = c ^ 2 ∧ Par (F.q E) (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2) ∧
        nsq (F.q E) ≠ c ^ 2 ∧ Par (F.p T) (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2) ∧ Par (F.q T) (toV2 (X - Y))) := by
  obtain ⟨⟨hXY, -, -, -, -⟩, -, σ, -, ⟨iΔ, mΔ, hSΔ, hOΔ, hendΔ⟩, hall, -, -, ⟨iE, mE, hOE, hnotc, hex⟩, -, hPiv⟩ := hL
  have hvΔ : ∃ k, (D.tile iΔ).pts k = Y := by
    rcases hendΔ with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hvE : ∃ k, (D.tile iE).pts k = Y := by
    rcases hex with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have memΔ : Y ∈ (D.tile iΔ).carrier := by
    obtain ⟨k, hk⟩ := hvΔ; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  have memE : Y ∈ (D.tile iE).carrier := by
    obtain ⟨k, hk⟩ := hvE; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  obtain ⟨iT, hmemT, mT, hYo, hT1, hT2⟩ := side2_orient D.toDissection hXY hPiv F
  have hsΔ := supp_end D.toDissection F ⟨iΔ, memΔ⟩ hXY mΔ hSΔ hendΔ hvΔ σ hOΔ
  have hsE := ext_end D.toDissection F ⟨iE, memE⟩ hXY mE hvE σ hOE hex
  have hcΔ : dist ((D.tile iΔ).pts (mΔ + 1)) ((D.tile iΔ).pts (mΔ + 2)) = c := hall iΔ mΔ hSΔ hOΔ
  have hnc : dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) ^ 2 ≠ c ^ 2 :=
    sq_ne_of_ne dist_nonneg hc0 hnotc
  have hneg : toV2 (Y - X) = (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2) := by simp [toV2]
  refine ⟨σ, ⟨iΔ, memΔ⟩, ⟨iE, memE⟩, ⟨iT, hmemT⟩, hvΔ, hvE, ⟨mT, hYo⟩, ?_, ?_⟩
  · intro hσ
    obtain ⟨a1, a2⟩ := hsΔ.1 hσ
    obtain ⟨b1, b2⟩ := hsE.1 hσ
    exact ⟨a1, by rw [a2, hcΔ], by rw [← hneg]; exact b1, by rw [b2]; exact hnc, (hT1 hσ).1, (hT1 hσ).2⟩
  · intro hσ
    obtain ⟨a1, a2⟩ := hsΔ.2 hσ
    obtain ⟨b1, b2⟩ := hsE.2 hσ
    exact ⟨a1, by rw [a2, hcΔ], by rw [← hneg]; exact b1, by rw [b2]; exact hnc, (hT2 hσ).1, (hT2 hσ).2⟩

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.link_spokes
#print axioms Erdos634.Draft.BeesonL72.link_interior
