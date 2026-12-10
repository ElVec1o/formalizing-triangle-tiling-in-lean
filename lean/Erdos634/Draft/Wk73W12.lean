import Erdos634.Draft.Wk73M12b

/-!
# Wk73W12: the corner data with checked literal enclosures (`n = 12`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  `Wf12 i k` is the exact corner (data) carrying the literal enclosure.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWall12 : ∀ j, 0 ≤ j → j < 84 → (List.range 4).all (fun k => ivWok12 j k) = true := (union_range (union_range (union_range (union_range (union_range ivWc12_0 ivWc12_1) ivWc12_2) ivWc12_3) ivWc12_4) ivWc12_5)

theorem ivWok_pair12 (i k : ℕ) (hi : i < 84) (hk : k < 4) :
    ivIncl (TW12.iv (Wraw12 i k).1) (ivWd12 i k).1 = true ∧ ivIncl (TW12.iv (Wraw12 i k).2) (ivWd12 i k).2 = true := by
  have h := range4_of_all (ivWall12 i (Nat.zero_le _) hi) hk
  unfold ivWok12 at h
  simpa [Bool.and_eq_true] using h

noncomputable def Wfn12 (i k : ℕ) : FA12.S × FA12.S :=
  if h : i < 84 ∧ k < 4 then
    (litFS TW12 (Wraw12 i k).1 (ivWd12 i k).1 (ivWok_pair12 i k h.1 h.2).1,
     litFS TW12 (Wraw12 i k).2 (ivWd12 i k).2 (ivWok_pair12 i k h.1 h.2).2)
  else (lift TW12 (Wraw12 i k).1, lift TW12 (Wraw12 i k).2)

noncomputable def Wf12 (i : Fin 84) (k : Fin 4) : FA12.S × FA12.S := Wfn12 i.val k.val

noncomputable def vtxP12 (i : ℕ) : Bool :=
  if h : i < 84 then vtxOKx ctx12 (pd12 ⟨i, h⟩) (Wf12 ⟨i, h⟩) else true

noncomputable def contP12 (i : ℕ) : Bool :=
  if h : i < 84 then containOneW FA12 12 R8f12 XYf12 (Wf12 ⟨i, h⟩) else true

noncomputable def ownPik12 (i k : ℕ) : Bool :=
  if h : i < 84 ∧ k < 4 then (!usedBit12 i k || ownOneW FA12 (Wf12 ⟨i, h.1⟩) ⟨k, h.2⟩) else true

noncomputable def crossP12 (i j : ℕ) : Bool :=
  if h : i < 84 ∧ j < 84 then (crossOKW FA12 (Wf12 ⟨i, h.1⟩) (Wf12 ⟨j, h.2⟩) (sepEn12 i j) && ownUsed12 i j) else true

end Erdos634.Draft.Wk73
