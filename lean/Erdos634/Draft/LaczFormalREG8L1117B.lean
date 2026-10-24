-- Draft/LaczFormalREG8L1117B.lean -- BM-L1117 chunk B: THE CHORD LEMMA.  A chord `E F` of length `a`, `b` or `c` (E on side i, F on side i+1, both open sides, joined by a tile edge)
--   has on EACH side a walk consisting of exactly ONE step (printed Lemma 11.17 uses this for the far side; the print's "a - b is composed of b edges" is replaced by `Ctx.hchord`
--   (an edge is not a sum of >= 2 edges) plus this single-step statement).
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.8 and 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117A
import Erdos634.Draft.BeesonIso3i

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

/-- A nonempty list of steps whose lengths are tile edges and add up to a tile edge has exactly one step. -/
theorem len_eq_one {C : CongruentRegionDissection N} {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    {L : List (Fin N × Plane × Plane)} {l : ℝ} (hmem : ∀ x ∈ L.map (fun e => dist e.2.1 e.2.2), x = slen C 0 ∨ x = slen C 1 ∨ x = slen C 2)
    (hsum : (L.map (fun e => dist e.2.1 e.2.2)).sum = l) (hl : l = slen C 0 ∨ l = slen C 1 ∨ l = slen C 2) (hne : L ≠ []) : L.length = 1 := by
  obtain ⟨na, nb, nc, hcount, hs⟩ := sum_abc_card (slen C 0) (slen C 1) (slen C 2) _ hmem
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  by_contra hne1
  have h2 : 2 ≤ na + nb + nc := by rw [List.length_map] at hcount; omega
  exact S.hchord hl h2 (by rw [← hsum, hs])

theorem walkT_single {D : RegionDissection N} {d : V2} {X Y : Plane} {L : List (Fin N × Plane × Plane)} (W : WalkT D d X Y L) (h : L.length = 1) :
    ∃ j, L = [(j, X, Y)] ∧ TriStep (D.tile j) d X Y := by
  cases W with
  | nil => simp at h
  | @cons i X0 X1 Y0 L' hS W' =>
    have hL' : L' = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst hL'
    cases W'
    exact ⟨i, rfl, hS⟩

theorem walkR_single {D : RegionDissection N} {d : V2} {X Y : Plane} {L : List (Fin N × Plane × Plane)} (W : WalkR D d X Y L) (h : L.length = 1) :
    ∃ j, L = [(j, X, Y)] ∧ TriStep (D.tile j) (neg2 d) Y X := by
  cases W with
  | nil => simp at h
  | @cons i X0 X1 Y0 L' hS W' =>
    have hL' : L' = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst hL'
    cases W'
    exact ⟨i, rfl, hS⟩

/-- **Chord lemma.**  A chord `E F` which is a tile edge (`E` on the open side `i`, `F` on the open side `i+1`) of length `a`, `b` or `c`: the left walk `E -> F` and the right walk `E -> F`
each consist of exactly one step, a tile having the whole chord as an edge. -/
theorem chord_both_single {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    (i : Fin M) {t t' : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ht0' : 0 < t') {E F : Plane} (hE : E = (1 - t) • P.v i + t • P.v (i + 1))
    (hF : F = (1 - t') • P.v (i + 1) + t' • P.v (i + 1 + 1)) {i0 : Fin N} {kE kF : Fin 3} (hkE : (C.tile i0).pts kE = E) (hkF : (C.tile i0).pts kF = F) (hEF : E ≠ F) :
    ∃ jL jR, TriStep (C.tile jL) (toV2 (F - E)) E F ∧ TriStep (C.tile jR) (neg2 (toV2 (F - E))) F E := by
  obtain ⟨LL, LR, WL, WR, hLL, hLR⟩ := chord_walk_both C.toRegionDissection P S.hreg i ht0 ht1 ht0' hE hF hkE hkF hEF
  have hl : dist E F = slen C 0 ∨ dist E F = slen C 1 ∨ dist E F = slen C 2 := by
    rcases tile_step C.toRegionDissection hEF hkE hkF with hS | hS
    · exact side_len_mem C idx S.hidx hS
    · have := side_len_mem C idx S.hidx hS
      rwa [dist_comm] at this
  have hmemL : ∀ x ∈ LL.map (fun e => dist e.2.1 e.2.2), x = slen C 0 ∨ x = slen C 1 ∨ x = slen C 2 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact side_len_mem C idx S.hidx (walkT_mem_step WL e he)
  have hmemR : ∀ x ∈ LR.map (fun e => dist e.2.1 e.2.2), x = slen C 0 ∨ x = slen C 1 ∨ x = slen C 2 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := side_len_mem C idx S.hidx (walkR_mem_step WR e he)
    rwa [dist_comm] at this
  have h1L := len_eq_one S hmemL (walkT_dist_sum WL) hl hLL
  have h1R := len_eq_one S hmemR (walkR_dist_sum WR) hl hLR
  obtain ⟨jL, -, hSL⟩ := walkT_single WL h1L
  obtain ⟨jR, -, hSR⟩ := walkR_single WR h1R
  exact ⟨jL, jR, hSL, hSR⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.chord_both_single
