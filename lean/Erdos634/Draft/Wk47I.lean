import Mathlib
import Erdos634.Draft.Wk47F

/-!
# Wk47I: Theorem 14 for every simple polygon with proper corners, in EITHER orientation (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14: "a polygon P"), Beeson-Zhang (corpus: `Wk25ShoeW01.shoe_pos_of_W01'`, `simple_wind_dichotomy_plane`, `revLoop`).

`Wk47F.thm14_loop` assumes `0 < shoe` (the print's own WLOG "vertices listed counterclockwise").  Here that assumption is removed:
* `inj_of_corner`: a `SimpleLoop` with proper corners has injective vertices.
* `shoe_ne_zero_of_simple`: the shoelace sum of such a loop is positive or negative (Jordan-type dichotomy `{0, sigma}` with `sigma = +-1`, ear induction).
* `loopRegion_rev`, `F0_rev`: the reversed loop has the same region and the same vertex-coordinate field.
* `thm14_simple`: Theorem 14 for every `SimpleLoop (m+3)` with proper corners (`oriP != 0` at every vertex), no orientation hypothesis.
-/

namespace Erdos634.Draft.Wk47I

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk44F (F0)
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

theorem inj_of_corner {m : ℕ} (P : SimpleLoop (m + 3))
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) : Function.Injective P.v := by
  rcases Erdos634.Draft.Wk41A.loop_inj_or_const P with h | h
  · exact h
  · exfalso
    apply hcorner 0
    rw [h (0 - 1), h (0 + 1), h 0]
    unfold oriP
    ring

theorem shoe_ne_zero_of_simple {m : ℕ} (P : SimpleLoop (m + 3))
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) :
    0 < shoe P.v ∨ shoe P.v < 0 := by
  have hinj := inj_of_corner P hcorner
  have hn : 3 ≤ m + 3 := by omega
  obtain ⟨σ, hσ, hd⟩ := Erdos634.Draft.LaczFormal.WN.simple_wind_dichotomy_plane (simplePolyP_of_loop P) hinj hn
  rcases hσ with rfl | rfl
  · left
    exact Erdos634.Draft.Wk25ShoeW01.shoe_pos_of_W01' hn P hinj (fun z hz => hd z hz)
  · right
    have hinjR : Function.Injective (revLoop P).v := fun a b h => neg_injective (hinj h)
    have hWR : W01 (revLoop P).v := by
      intro z hz
      rw [edgeSetP_rev] at hz
      rw [windP_rev P z hz]
      rcases hd z hz with h | h
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num
    have := Erdos634.Draft.Wk25ShoeW01.shoe_pos_of_W01' hn (revLoop P) hinjR hWR
    have e : shoe (revLoop P).v = - shoe P.v := Erdos634.Draft.Wk25Shoe.shoe_rev P.v
    linarith

theorem loopRegion_rev {n : ℕ} [NeZero n] (P : SimpleLoop n) : loopRegion (revLoop P) = loopRegion P := by
  unfold loopRegion
  congr 1
  ext z
  simp only [Set.mem_setOf_eq]
  rw [edgeSetP_rev]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [windP_rev P z h1] at h2
    exact fun h => h2 (by rw [h]; simp)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [windP_rev P z h1]
    exact neg_ne_zero.mpr h2

theorem F0_rev {m : ℕ} (P : SimpleLoop (m + 3)) : F0 (revLoop P) = F0 P := by
  unfold F0
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i, v⟩, rfl⟩
    exact ⟨(-i, v), rfl⟩
  · rintro ⟨⟨i, v⟩, rfl⟩
    exact ⟨(-i, v), by show P.v (-(-i)) v = P.v i v; rw [neg_neg]⟩

theorem hcorner_rev {m : ℕ} (P : SimpleLoop (m + 3))
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) :
    ∀ i : Fin (m + 3), oriP ((revLoop P).v (i - 1)) ((revLoop P).v i) ((revLoop P).v (i + 1)) ≠ 0 := by
  intro i
  have e1 : (revLoop P).v (i - 1) = P.v (-i + 1) := by show P.v (-(i - 1)) = _; congr 1; abel
  have e2 : (revLoop P).v (i + 1) = P.v (-i - 1) := by show P.v (-(i + 1)) = _; congr 1; abel
  have e3 : (revLoop P).v i = P.v (-i) := rfl
  rw [e1, e2, e3, oriP_swap]
  have := hcorner (-i)
  intro h
  apply this
  linarith

/-- **Theorem 14 (Laczkovich 1990), every simple polygon with proper corners, either orientation.** -/
theorem thm14_simple {m N : ℕ} (P : SimpleLoop (m + 3))
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : Erdos634.Draft.LaczFormal.RG.SimRD N) (hreg : D.region = loopRegion P) :
    ∀ l : Fin 3, IsAlgebraic (F0 P) (lcot (D.model.angleAt l)) := by
  rcases shoe_ne_zero_of_simple P hcorner with h | h
  · exact Erdos634.Draft.Wk47F.thm14_loop P h hcorner D hreg
  · have hs : 0 < shoe (revLoop P).v := by
      have e : shoe (revLoop P).v = - shoe P.v := Erdos634.Draft.Wk25Shoe.shoe_rev P.v
      linarith
    rw [← F0_rev P]
    exact Erdos634.Draft.Wk47F.thm14_loop (revLoop P) hs (hcorner_rev P hcorner) D (hreg.trans (loopRegion_rev P).symm)

end Erdos634.Draft.Wk47I

#print axioms Erdos634.Draft.Wk47I.inj_of_corner
#print axioms Erdos634.Draft.Wk47I.shoe_ne_zero_of_simple
#print axioms Erdos634.Draft.Wk47I.loopRegion_rev
#print axioms Erdos634.Draft.Wk47I.F0_rev
#print axioms Erdos634.Draft.Wk47I.thm14_simple
