import Erdos634.Draft.Wk73M11q

/-!
# Wk73W11: the corner data with checked literal enclosures (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  `Wf11 i k` is the exact corner (data) carrying the literal enclosure.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWall11 : ∀ j, 0 ≤ j → j < 66 → (List.range 4).all (fun k => ivWok11 j k) = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range ivWc11_0 ivWc11_1) ivWc11_2) ivWc11_3) ivWc11_4) ivWc11_5) ivWc11_6) ivWc11_7) ivWc11_8) ivWc11_9) ivWc11_10) ivWc11_11) ivWc11_12) ivWc11_13) ivWc11_14) ivWc11_15) ivWc11_16) ivWc11_17) ivWc11_18) ivWc11_19) ivWc11_20) ivWc11_21) ivWc11_22) ivWc11_23) ivWc11_24) ivWc11_25) ivWc11_26) ivWc11_27) ivWc11_28) ivWc11_29) ivWc11_30) ivWc11_31) ivWc11_32) ivWc11_33) ivWc11_34) ivWc11_35) ivWc11_36) ivWc11_37) ivWc11_38) ivWc11_39) ivWc11_40) ivWc11_41) ivWc11_42) ivWc11_43) ivWc11_44) ivWc11_45) ivWc11_46) ivWc11_47) ivWc11_48) ivWc11_49) ivWc11_50) ivWc11_51) ivWc11_52) ivWc11_53) ivWc11_54) ivWc11_55) ivWc11_56) ivWc11_57) ivWc11_58) ivWc11_59) ivWc11_60) ivWc11_61) ivWc11_62) ivWc11_63) ivWc11_64) ivWc11_65)

theorem ivWok_pair11 (i k : ℕ) (hi : i < 66) (hk : k < 4) :
    ivIncl (TW11.iv (Wraw11 i k).1) (ivWd11 i k).1 = true ∧ ivIncl (TW11.iv (Wraw11 i k).2) (ivWd11 i k).2 = true := by
  have h := range4_of_all (ivWall11 i (Nat.zero_le _) hi) hk
  unfold ivWok11 at h
  simpa [Bool.and_eq_true] using h

noncomputable def Wfn11 (i k : ℕ) : FA11.S × FA11.S :=
  if h : i < 66 ∧ k < 4 then
    (litFS TW11 (Wraw11 i k).1 (ivWd11 i k).1 (ivWok_pair11 i k h.1 h.2).1,
     litFS TW11 (Wraw11 i k).2 (ivWd11 i k).2 (ivWok_pair11 i k h.1 h.2).2)
  else (lift TW11 (Wraw11 i k).1, lift TW11 (Wraw11 i k).2)

noncomputable def Wf11 (i : Fin 66) (k : Fin 4) : FA11.S × FA11.S := Wfn11 i.val k.val

noncomputable def vtxP11 (i : ℕ) : Bool :=
  if h : i < 66 then (List.finRange 4).all (fun k => vtxOKxk ctx11 (pd11 ⟨i, h⟩) (Wf11 ⟨i, h⟩) k) else true

noncomputable def contP11 (i : ℕ) : Bool :=
  if h : i < 66 then containOneW FA11 11 R8f11 XYf11 (Wf11 ⟨i, h⟩) else true

noncomputable def ownPik11 (i k : ℕ) : Bool :=
  if h : i < 66 ∧ k < 4 then (!usedBit11 i k || ownOneW FA11 (Wf11 ⟨i, h.1⟩) ⟨k, h.2⟩) else true

noncomputable def crossP11 (i j : ℕ) : Bool :=
  if h : i < 66 ∧ j < 66 then (crossOKW FA11 (Wf11 ⟨i, h.1⟩) (Wf11 ⟨j, h.2⟩) (sepEn11 i j) && ownUsed11 i j) else true

end Erdos634.Draft.Wk73
