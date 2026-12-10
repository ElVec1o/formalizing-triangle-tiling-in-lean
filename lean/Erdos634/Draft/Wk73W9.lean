import Erdos634.Draft.Wk73M9a

/-!
# Wk73W9: the corner data with checked literal enclosures (`n = 9`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  `Wf9 i k` is the exact corner (data) carrying the literal enclosure.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWall9 : ∀ j, 0 ≤ j → j < 36 → (List.range 4).all (fun k => ivWok9 j k) = true := (union_range (union_range ivWc9_0 ivWc9_1) ivWc9_2)

theorem ivWok_pair9 (i k : ℕ) (hi : i < 36) (hk : k < 4) :
    ivIncl (TW9.iv (Wraw9 i k).1) (ivWd9 i k).1 = true ∧ ivIncl (TW9.iv (Wraw9 i k).2) (ivWd9 i k).2 = true := by
  have h := range4_of_all (ivWall9 i (Nat.zero_le _) hi) hk
  unfold ivWok9 at h
  simpa [Bool.and_eq_true] using h

noncomputable def Wfn9 (i k : ℕ) : FA9.S × FA9.S :=
  if h : i < 36 ∧ k < 4 then
    (litFS TW9 (Wraw9 i k).1 (ivWd9 i k).1 (ivWok_pair9 i k h.1 h.2).1,
     litFS TW9 (Wraw9 i k).2 (ivWd9 i k).2 (ivWok_pair9 i k h.1 h.2).2)
  else (lift TW9 (Wraw9 i k).1, lift TW9 (Wraw9 i k).2)

noncomputable def Wf9 (i : Fin 36) (k : Fin 4) : FA9.S × FA9.S := Wfn9 i.val k.val

noncomputable def vtxP9 (i : ℕ) : Bool :=
  if h : i < 36 then vtxOKx ctx9 (pd9 ⟨i, h⟩) (Wf9 ⟨i, h⟩) else true

noncomputable def contP9 (i : ℕ) : Bool :=
  if h : i < 36 then containOneW FA9 9 R8f9 XYf9 (Wf9 ⟨i, h⟩) else true

noncomputable def ownPik9 (i k : ℕ) : Bool :=
  if h : i < 36 ∧ k < 4 then (!usedBit9 i k || ownOneW FA9 (Wf9 ⟨i, h.1⟩) ⟨k, h.2⟩) else true

noncomputable def crossP9 (i j : ℕ) : Bool :=
  if h : i < 36 ∧ j < 36 then (crossOKW FA9 (Wf9 ⟨i, h.1⟩) (Wf9 ⟨j, h.2⟩) (sepEn9 i j) && ownUsed9 i j) else true

end Erdos634.Draft.Wk73
