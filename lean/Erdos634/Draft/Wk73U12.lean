import Erdos634.Draft.Wk73S1222

/-!
# Wk73U12: DCG 19 Theorem 2 for `n = 12`: `thm2_n12 : Thm2Stmt 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Statement `Thm2Stmt 12` (`Wk56A`): for every `ρ > 0` the regular `12`-gon of apothem `ρ` is a union, with pairwise disjoint interiors, of finitely many pairwise similar symmetric trapezoids of ONE model `(c, b, h)`.  Proved by `thm2_of_cover_W2` (Wk73H, the cover argument of Wk72J with own/cross tests) over the lazy algebra `fastAlg TW12`.  Not claimed: the bridge `s(R_n) = ∞` (Prop 1).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

set_option maxHeartbeats 0

theorem vtx_all12 : ∀ j, 0 ≤ j → j < 84 → vtxP12 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range vtxc12_0 vtxc12_1) vtxc12_2) vtxc12_3) vtxc12_4) vtxc12_5) vtxc12_6) vtxc12_7) vtxc12_8) vtxc12_9) vtxc12_10) vtxc12_11) vtxc12_12) vtxc12_13) vtxc12_14) vtxc12_15) vtxc12_16) vtxc12_17) vtxc12_18) vtxc12_19) vtxc12_20)

theorem cont_all12 : ∀ j, 0 ≤ j → j < 84 → contP12 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range contc12_0 contc12_1) contc12_2) contc12_3) contc12_4) contc12_5) contc12_6) contc12_7) contc12_8) contc12_9) contc12_10)

theorem own_all12 : ∀ j, 0 ≤ j → j < 84 → (List.range 4).all (fun k => ownPik12 j k) = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range ownc12_0 ownc12_1) ownc12_2) ownc12_3) ownc12_4) ownc12_5) ownc12_6) ownc12_7) ownc12_8) ownc12_9) ownc12_10) ownc12_11) ownc12_12) ownc12_13) ownc12_14) ownc12_15) ownc12_16) ownc12_17) ownc12_18) ownc12_19) ownc12_20) ownc12_21) ownc12_22) ownc12_23) ownc12_24) ownc12_25) ownc12_26) ownc12_27) ownc12_28) ownc12_29) ownc12_30) ownc12_31) ownc12_32) ownc12_33) ownc12_34) ownc12_35) ownc12_36) ownc12_37) ownc12_38) ownc12_39) ownc12_40) ownc12_41)

theorem crossAll12 : ∀ i j : ℕ, i + 1 ≤ j → j < 84 → i < 84 → crossP12 i j = true := by
  intro i j h1 h2 h3
  interval_cases i
  · exact crossRow12_0 j (by omega) h2
  · exact crossRow12_1 j (by omega) h2
  · exact crossRow12_2 j (by omega) h2
  · exact crossRow12_3 j (by omega) h2
  · exact crossRow12_4 j (by omega) h2
  · exact crossRow12_5 j (by omega) h2
  · exact crossRow12_6 j (by omega) h2
  · exact crossRow12_7 j (by omega) h2
  · exact crossRow12_8 j (by omega) h2
  · exact crossRow12_9 j (by omega) h2
  · exact crossRow12_10 j (by omega) h2
  · exact crossRow12_11 j (by omega) h2
  · exact crossRow12_12 j (by omega) h2
  · exact crossRow12_13 j (by omega) h2
  · exact crossRow12_14 j (by omega) h2
  · exact crossRow12_15 j (by omega) h2
  · exact crossRow12_16 j (by omega) h2
  · exact crossRow12_17 j (by omega) h2
  · exact crossRow12_18 j (by omega) h2
  · exact crossRow12_19 j (by omega) h2
  · exact crossRow12_20 j (by omega) h2
  · exact crossRow12_21 j (by omega) h2
  · exact crossRow12_22 j (by omega) h2
  · exact crossRow12_23 j (by omega) h2
  · exact crossRow12_24 j (by omega) h2
  · exact crossRow12_25 j (by omega) h2
  · exact crossRow12_26 j (by omega) h2
  · exact crossRow12_27 j (by omega) h2
  · exact crossRow12_28 j (by omega) h2
  · exact crossRow12_29 j (by omega) h2
  · exact crossRow12_30 j (by omega) h2
  · exact crossRow12_31 j (by omega) h2
  · exact crossRow12_32 j (by omega) h2
  · exact crossRow12_33 j (by omega) h2
  · exact crossRow12_34 j (by omega) h2
  · exact crossRow12_35 j (by omega) h2
  · exact crossRow12_36 j (by omega) h2
  · exact crossRow12_37 j (by omega) h2
  · exact crossRow12_38 j (by omega) h2
  · exact crossRow12_39 j (by omega) h2
  · exact crossRow12_40 j (by omega) h2
  · exact crossRow12_41 j (by omega) h2
  · exact crossRow12_42 j (by omega) h2
  · exact crossRow12_43 j (by omega) h2
  · exact crossRow12_44 j (by omega) h2
  · exact crossRow12_45 j (by omega) h2
  · exact crossRow12_46 j (by omega) h2
  · exact crossRow12_47 j (by omega) h2
  · exact crossRow12_48 j (by omega) h2
  · exact crossRow12_49 j (by omega) h2
  · exact crossRow12_50 j (by omega) h2
  · exact crossRow12_51 j (by omega) h2
  · exact crossRow12_52 j (by omega) h2
  · exact crossRow12_53 j (by omega) h2
  · exact crossRow12_54 j (by omega) h2
  · exact crossRow12_55 j (by omega) h2
  · exact crossRow12_56 j (by omega) h2
  · exact crossRow12_57 j (by omega) h2
  · exact crossRow12_58 j (by omega) h2
  · exact crossRow12_59 j (by omega) h2
  · exact crossRow12_60 j (by omega) h2
  · exact crossRow12_61 j (by omega) h2
  · exact crossRow12_62 j (by omega) h2
  · exact crossRow12_63 j (by omega) h2
  · exact crossRow12_64 j (by omega) h2
  · exact crossRow12_65 j (by omega) h2
  · exact crossRow12_66 j (by omega) h2
  · exact crossRow12_67 j (by omega) h2
  · exact crossRow12_68 j (by omega) h2
  · exact crossRow12_69 j (by omega) h2
  · exact crossRow12_70 j (by omega) h2
  · exact crossRow12_71 j (by omega) h2
  · exact crossRow12_72 j (by omega) h2
  · exact crossRow12_73 j (by omega) h2
  · exact crossRow12_74 j (by omega) h2
  · exact crossRow12_75 j (by omega) h2
  · exact crossRow12_76 j (by omega) h2
  · exact crossRow12_77 j (by omega) h2
  · exact crossRow12_78 j (by omega) h2
  · exact crossRow12_79 j (by omega) h2
  · exact crossRow12_80 j (by omega) h2
  · exact crossRow12_81 j (by omega) h2
  · exact crossRow12_82 j (by omega) h2
  · omega

theorem thm2_n12 : Thm2Stmt 12 := by
  refine thm2_of_cover_W2 12 (by norm_num) ctx12 R8f12 R8_pos12 pd12 Wf12 XYf12 ?_ xy_ok12 ?_ ?_ ?_ area_ok12
  · intro i
    have h := pos_all12 i.val (Nat.zero_le _) i.isLt
    unfold posP12 at h
    rw [dif_pos i.isLt] at h
    exact h
  · intro i
    have h := vtx_all12 i.val (Nat.zero_le _) i.isLt
    unfold vtxP12 at h
    rw [dif_pos i.isLt] at h
    exact vtxOK_of_x h
  · intro i
    have h := cont_all12 i.val (Nat.zero_le _) i.isLt
    unfold contP12 at h
    rw [dif_pos i.isLt] at h
    exact h
  · intro i j hij
    refine ⟨sepEn12 i.val j.val, ?_⟩
    rw [sepOKW_split]
    have hc := crossAll12 i.val j.val hij j.isLt i.isLt
    unfold crossP12 at hc
    rw [dif_pos ⟨i.isLt, j.isLt⟩, Bool.and_eq_true] at hc
    have hused := hc.2
    unfold ownUsed12 at hused
    have e8 : sepEn12 i.val j.val < 8 := Nat.mod_lt _ (by norm_num)
    have ho : ownOKW FA12 (Wf12 i) (Wf12 j) (sepEn12 i.val j.val) = true := by
      by_cases h4 : sepEn12 i.val j.val < 4
      · apply ownOKW_of_lt _ _ _ h4
        have h := range4_of_all (own_all12 i.val (Nat.zero_le _) i.isLt) h4
        unfold ownPik12 at h
        rw [dif_pos ⟨i.isLt, h4⟩] at h
        rw [if_pos h4] at hused
        rw [hused] at h
        simpa using h
      · apply ownOKW_of_ge _ _ _ h4 e8
        have h := range4_of_all (own_all12 j.val (Nat.zero_le _) j.isLt) (show sepEn12 i.val j.val - 4 < 4 by omega)
        unfold ownPik12 at h
        rw [dif_pos ⟨j.isLt, (show sepEn12 i.val j.val - 4 < 4 by omega)⟩] at h
        rw [if_neg h4] at hused
        rw [hused] at h
        simpa using h
    rw [ho, hc.1]; rfl

end Erdos634.Draft.Wk73
