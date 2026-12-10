import Erdos634.Draft.Wk73S1168

/-!
# Wk73U11: DCG 19 Theorem 2 for `n = 11`: `thm2_n11 : Thm2Stmt 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Statement `Thm2Stmt 11` (`Wk56A`): for every `ρ > 0` the regular `11`-gon of apothem `ρ` is a union, with pairwise disjoint interiors, of finitely many pairwise similar symmetric trapezoids of ONE model `(c, b, h)`.  Proved by `thm2_of_cover_W2` (Wk73H, the cover argument of Wk72J with own/cross tests) over the lazy algebra `fastAlg TW11`.  Not claimed: the bridge `s(R_n) = ∞` (Prop 1).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

set_option maxHeartbeats 0

theorem vtx_all11 : ∀ j, 0 ≤ j → j < 66 → vtxP11 j = true := by
  intro j _ hj
  interval_cases j
  · exact vtxrow11_0
  · exact vtxrow11_1
  · exact vtxrow11_2
  · exact vtxrow11_3
  · exact vtxrow11_4
  · exact vtxrow11_5
  · exact vtxrow11_6
  · exact vtxrow11_7
  · exact vtxrow11_8
  · exact vtxrow11_9
  · exact vtxrow11_10
  · exact vtxrow11_11
  · exact vtxrow11_12
  · exact vtxrow11_13
  · exact vtxrow11_14
  · exact vtxrow11_15
  · exact vtxrow11_16
  · exact vtxrow11_17
  · exact vtxrow11_18
  · exact vtxrow11_19
  · exact vtxrow11_20
  · exact vtxrow11_21
  · exact vtxrow11_22
  · exact vtxrow11_23
  · exact vtxrow11_24
  · exact vtxrow11_25
  · exact vtxrow11_26
  · exact vtxrow11_27
  · exact vtxrow11_28
  · exact vtxrow11_29
  · exact vtxrow11_30
  · exact vtxrow11_31
  · exact vtxrow11_32
  · exact vtxrow11_33
  · exact vtxrow11_34
  · exact vtxrow11_35
  · exact vtxrow11_36
  · exact vtxrow11_37
  · exact vtxrow11_38
  · exact vtxrow11_39
  · exact vtxrow11_40
  · exact vtxrow11_41
  · exact vtxrow11_42
  · exact vtxrow11_43
  · exact vtxrow11_44
  · exact vtxrow11_45
  · exact vtxrow11_46
  · exact vtxrow11_47
  · exact vtxrow11_48
  · exact vtxrow11_49
  · exact vtxrow11_50
  · exact vtxrow11_51
  · exact vtxrow11_52
  · exact vtxrow11_53
  · exact vtxrow11_54
  · exact vtxrow11_55
  · exact vtxrow11_56
  · exact vtxrow11_57
  · exact vtxrow11_58
  · exact vtxrow11_59
  · exact vtxrow11_60
  · exact vtxrow11_61
  · exact vtxrow11_62
  · exact vtxrow11_63
  · exact vtxrow11_64
  · exact vtxrow11_65

theorem own_all11 : ∀ j, 0 ≤ j → j < 66 → (List.range 4).all (fun k => ownPik11 j k) = true := by
  intro j _ hj
  interval_cases j
  · exact ownrow11_0
  · exact ownrow11_1
  · exact ownrow11_2
  · exact ownrow11_3
  · exact ownrow11_4
  · exact ownrow11_5
  · exact ownrow11_6
  · exact ownrow11_7
  · exact ownrow11_8
  · exact ownrow11_9
  · exact ownrow11_10
  · exact ownrow11_11
  · exact ownrow11_12
  · exact ownrow11_13
  · exact ownrow11_14
  · exact ownrow11_15
  · exact ownrow11_16
  · exact ownrow11_17
  · exact ownrow11_18
  · exact ownrow11_19
  · exact ownrow11_20
  · exact ownrow11_21
  · exact ownrow11_22
  · exact ownrow11_23
  · exact ownrow11_24
  · exact ownrow11_25
  · exact ownrow11_26
  · exact ownrow11_27
  · exact ownrow11_28
  · exact ownrow11_29
  · exact ownrow11_30
  · exact ownrow11_31
  · exact ownrow11_32
  · exact ownrow11_33
  · exact ownrow11_34
  · exact ownrow11_35
  · exact ownrow11_36
  · exact ownrow11_37
  · exact ownrow11_38
  · exact ownrow11_39
  · exact ownrow11_40
  · exact ownrow11_41
  · exact ownrow11_42
  · exact ownrow11_43
  · exact ownrow11_44
  · exact ownrow11_45
  · exact ownrow11_46
  · exact ownrow11_47
  · exact ownrow11_48
  · exact ownrow11_49
  · exact ownrow11_50
  · exact ownrow11_51
  · exact ownrow11_52
  · exact ownrow11_53
  · exact ownrow11_54
  · exact ownrow11_55
  · exact ownrow11_56
  · exact ownrow11_57
  · exact ownrow11_58
  · exact ownrow11_59
  · exact ownrow11_60
  · exact ownrow11_61
  · exact ownrow11_62
  · exact ownrow11_63
  · exact ownrow11_64
  · exact ownrow11_65

theorem cont_all11 : ∀ j, 0 ≤ j → j < 66 → contP11 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range contc11_0 contc11_1) contc11_2) contc11_3) contc11_4) contc11_5) contc11_6) contc11_7) contc11_8) contc11_9) contc11_10) contc11_11) contc11_12) contc11_13) contc11_14) contc11_15) contc11_16) contc11_17) contc11_18)

theorem crossAll11 : ∀ i j : ℕ, i + 1 ≤ j → j < 66 → i < 66 → crossP11 i j = true := by
  intro i j h1 h2 h3
  interval_cases i
  · exact crossRow11_0 j (by omega) h2
  · exact crossRow11_1 j (by omega) h2
  · exact crossRow11_2 j (by omega) h2
  · exact crossRow11_3 j (by omega) h2
  · exact crossRow11_4 j (by omega) h2
  · exact crossRow11_5 j (by omega) h2
  · exact crossRow11_6 j (by omega) h2
  · exact crossRow11_7 j (by omega) h2
  · exact crossRow11_8 j (by omega) h2
  · exact crossRow11_9 j (by omega) h2
  · exact crossRow11_10 j (by omega) h2
  · exact crossRow11_11 j (by omega) h2
  · exact crossRow11_12 j (by omega) h2
  · exact crossRow11_13 j (by omega) h2
  · exact crossRow11_14 j (by omega) h2
  · exact crossRow11_15 j (by omega) h2
  · exact crossRow11_16 j (by omega) h2
  · exact crossRow11_17 j (by omega) h2
  · exact crossRow11_18 j (by omega) h2
  · exact crossRow11_19 j (by omega) h2
  · exact crossRow11_20 j (by omega) h2
  · exact crossRow11_21 j (by omega) h2
  · exact crossRow11_22 j (by omega) h2
  · exact crossRow11_23 j (by omega) h2
  · exact crossRow11_24 j (by omega) h2
  · exact crossRow11_25 j (by omega) h2
  · exact crossRow11_26 j (by omega) h2
  · exact crossRow11_27 j (by omega) h2
  · exact crossRow11_28 j (by omega) h2
  · exact crossRow11_29 j (by omega) h2
  · exact crossRow11_30 j (by omega) h2
  · exact crossRow11_31 j (by omega) h2
  · exact crossRow11_32 j (by omega) h2
  · exact crossRow11_33 j (by omega) h2
  · exact crossRow11_34 j (by omega) h2
  · exact crossRow11_35 j (by omega) h2
  · exact crossRow11_36 j (by omega) h2
  · exact crossRow11_37 j (by omega) h2
  · exact crossRow11_38 j (by omega) h2
  · exact crossRow11_39 j (by omega) h2
  · exact crossRow11_40 j (by omega) h2
  · exact crossRow11_41 j (by omega) h2
  · exact crossRow11_42 j (by omega) h2
  · exact crossRow11_43 j (by omega) h2
  · exact crossRow11_44 j (by omega) h2
  · exact crossRow11_45 j (by omega) h2
  · exact crossRow11_46 j (by omega) h2
  · exact crossRow11_47 j (by omega) h2
  · exact crossRow11_48 j (by omega) h2
  · exact crossRow11_49 j (by omega) h2
  · exact crossRow11_50 j (by omega) h2
  · exact crossRow11_51 j (by omega) h2
  · exact crossRow11_52 j (by omega) h2
  · exact crossRow11_53 j (by omega) h2
  · exact crossRow11_54 j (by omega) h2
  · exact crossRow11_55 j (by omega) h2
  · exact crossRow11_56 j (by omega) h2
  · exact crossRow11_57 j (by omega) h2
  · exact crossRow11_58 j (by omega) h2
  · exact crossRow11_59 j (by omega) h2
  · exact crossRow11_60 j (by omega) h2
  · exact crossRow11_61 j (by omega) h2
  · exact crossRow11_62 j (by omega) h2
  · exact crossRow11_63 j (by omega) h2
  · exact crossRow11_64 j (by omega) h2
  · omega

theorem thm2_n11 : Thm2Stmt 11 := by
  refine thm2_of_cover_W3 11 (by norm_num) ctx11 R8f11 R8_pos11 pd11 Wf11 XYf11 ?_ xy_ok11 ?_ ?_ ?_
    (areaR_of_ring ctx11 11 (5 + 1) (by norm_num) R8f11 pd11 (by norm_num) ringEq_all11 area_ring11)
  · intro i
    have hr := ringEq_all11 i.val i.isLt
    have e := lam_ring FA11 pd11 11 i.val hr
    have hp := posRing11
    rw [List.all_eq_true] at hp
    have hp' := hp (i.val / 11) (List.mem_range.mpr (by have := i.isLt; omega))
    rw [← ev_lamN_eq FA11 pd11 i, e]
    exact FA11.pos_sound hp'
  · intro i
    have h := vtx_all11 i.val (Nat.zero_le _) i.isLt
    unfold vtxP11 at h
    rw [dif_pos i.isLt] at h
    apply vtxOK_of_xk
    intro k
    rw [List.all_eq_true] at h
    exact h k (List.mem_finRange k)
  · intro i
    have h := cont_all11 i.val (Nat.zero_le _) i.isLt
    unfold contP11 at h
    rw [dif_pos i.isLt] at h
    exact h
  · intro i j hij
    refine ⟨sepEn11 i.val j.val, ?_⟩
    rw [sepOKW_split]
    have hc := crossAll11 i.val j.val hij j.isLt i.isLt
    unfold crossP11 at hc
    rw [dif_pos ⟨i.isLt, j.isLt⟩, Bool.and_eq_true] at hc
    have hused := hc.2
    unfold ownUsed11 at hused
    have e8 : sepEn11 i.val j.val < 8 := Nat.mod_lt _ (by norm_num)
    have ho : ownOKW FA11 (Wf11 i) (Wf11 j) (sepEn11 i.val j.val) = true := by
      by_cases h4 : sepEn11 i.val j.val < 4
      · apply ownOKW_of_lt _ _ _ h4
        have h := range4_of_all (own_all11 i.val (Nat.zero_le _) i.isLt) h4
        unfold ownPik11 at h
        rw [dif_pos ⟨i.isLt, h4⟩] at h
        rw [if_pos h4] at hused
        rw [hused] at h
        simpa using h
      · apply ownOKW_of_ge _ _ _ h4 e8
        have h := range4_of_all (own_all11 j.val (Nat.zero_le _) j.isLt) (show sepEn11 i.val j.val - 4 < 4 by omega)
        unfold ownPik11 at h
        rw [dif_pos ⟨j.isLt, (show sepEn11 i.val j.val - 4 < 4 by omega)⟩] at h
        rw [if_neg h4] at hused
        rw [hused] at h
        simpa using h
    rw [ho, hc.1]; rfl

end Erdos634.Draft.Wk73
