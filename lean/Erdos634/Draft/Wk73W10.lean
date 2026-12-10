import Erdos634.Draft.Wk73M10a

/-!
# Wk73W10: the corner data with checked literal enclosures (`n = 10`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  `Wf10 i k` is the exact corner (data) carrying the literal enclosure.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWall10 : ∀ j, 0 ≤ j → j < 50 → (List.range 4).all (fun k => ivWok10 j k) = true := (union_range (union_range (union_range ivWc10_0 ivWc10_1) ivWc10_2) ivWc10_3)

theorem ivWok_pair10 (i k : ℕ) (hi : i < 50) (hk : k < 4) :
    ivIncl (TW10.iv (Wraw10 i k).1) (ivWd10 i k).1 = true ∧ ivIncl (TW10.iv (Wraw10 i k).2) (ivWd10 i k).2 = true := by
  have h := range4_of_all (ivWall10 i (Nat.zero_le _) hi) hk
  unfold ivWok10 at h
  simpa [Bool.and_eq_true] using h

noncomputable def Wfn10 (i k : ℕ) : FA10.S × FA10.S :=
  if h : i < 50 ∧ k < 4 then
    (litFS TW10 (Wraw10 i k).1 (ivWd10 i k).1 (ivWok_pair10 i k h.1 h.2).1,
     litFS TW10 (Wraw10 i k).2 (ivWd10 i k).2 (ivWok_pair10 i k h.1 h.2).2)
  else (lift TW10 (Wraw10 i k).1, lift TW10 (Wraw10 i k).2)

noncomputable def Wf10 (i : Fin 50) (k : Fin 4) : FA10.S × FA10.S := Wfn10 i.val k.val

noncomputable def vtxP10 (i : ℕ) : Bool :=
  if h : i < 50 then vtxOKx ctx10 (pd10 ⟨i, h⟩) (Wf10 ⟨i, h⟩) else true

noncomputable def contP10 (i : ℕ) : Bool :=
  if h : i < 50 then containOneW FA10 10 R8f10 XYf10 (Wf10 ⟨i, h⟩) else true

noncomputable def ownPik10 (i k : ℕ) : Bool :=
  if h : i < 50 ∧ k < 4 then (!usedBit10 i k || ownOneW FA10 (Wf10 ⟨i, h.1⟩) ⟨k, h.2⟩) else true

noncomputable def crossP10 (i j : ℕ) : Bool :=
  if h : i < 50 ∧ j < 50 then (crossOKW FA10 (Wf10 ⟨i, h.1⟩) (Wf10 ⟨j, h.2⟩) (sepEn10 i j) && ownUsed10 i j) else true

end Erdos634.Draft.Wk73
