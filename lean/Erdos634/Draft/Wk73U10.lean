import Erdos634.Draft.Wk73S1012

/-!
# Wk73U10: DCG 19 Theorem 2 for `n = 10`: `thm2_n10 : Thm2Stmt 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Statement `Thm2Stmt 10` (`Wk56A`): for every `ρ > 0` the regular `10`-gon of apothem `ρ` is a union, with pairwise disjoint interiors, of finitely many pairwise similar symmetric trapezoids of ONE model `(c, b, h)`.  Proved by `thm2_of_cover_W2` (Wk73H, the cover argument of Wk72J with own/cross tests) over the lazy algebra `fastAlg TW10`.  Not claimed: the bridge `s(R_n) = ∞` (Prop 1).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

set_option maxHeartbeats 0

theorem vtx_all10 : ∀ j, 0 ≤ j → j < 50 → vtxP10 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range vtxc10_0 vtxc10_1) vtxc10_2) vtxc10_3) vtxc10_4) vtxc10_5) vtxc10_6) vtxc10_7) vtxc10_8) vtxc10_9) vtxc10_10) vtxc10_11) vtxc10_12)

theorem cont_all10 : ∀ j, 0 ≤ j → j < 50 → contP10 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range contc10_0 contc10_1) contc10_2) contc10_3) contc10_4) contc10_5) contc10_6) contc10_7)

theorem own_all10 : ∀ j, 0 ≤ j → j < 50 → (List.range 4).all (fun k => ownPik10 j k) = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range ownc10_0 ownc10_1) ownc10_2) ownc10_3) ownc10_4) ownc10_5) ownc10_6) ownc10_7) ownc10_8) ownc10_9) ownc10_10) ownc10_11) ownc10_12) ownc10_13) ownc10_14) ownc10_15) ownc10_16) ownc10_17) ownc10_18) ownc10_19) ownc10_20) ownc10_21) ownc10_22) ownc10_23) ownc10_24)

theorem crossAll10 : ∀ i j : ℕ, i + 1 ≤ j → j < 50 → i < 50 → crossP10 i j = true := by
  intro i j h1 h2 h3
  interval_cases i
  · exact crossRow10_0 j (by omega) h2
  · exact crossRow10_1 j (by omega) h2
  · exact crossRow10_2 j (by omega) h2
  · exact crossRow10_3 j (by omega) h2
  · exact crossRow10_4 j (by omega) h2
  · exact crossRow10_5 j (by omega) h2
  · exact crossRow10_6 j (by omega) h2
  · exact crossRow10_7 j (by omega) h2
  · exact crossRow10_8 j (by omega) h2
  · exact crossRow10_9 j (by omega) h2
  · exact crossRow10_10 j (by omega) h2
  · exact crossRow10_11 j (by omega) h2
  · exact crossRow10_12 j (by omega) h2
  · exact crossRow10_13 j (by omega) h2
  · exact crossRow10_14 j (by omega) h2
  · exact crossRow10_15 j (by omega) h2
  · exact crossRow10_16 j (by omega) h2
  · exact crossRow10_17 j (by omega) h2
  · exact crossRow10_18 j (by omega) h2
  · exact crossRow10_19 j (by omega) h2
  · exact crossRow10_20 j (by omega) h2
  · exact crossRow10_21 j (by omega) h2
  · exact crossRow10_22 j (by omega) h2
  · exact crossRow10_23 j (by omega) h2
  · exact crossRow10_24 j (by omega) h2
  · exact crossRow10_25 j (by omega) h2
  · exact crossRow10_26 j (by omega) h2
  · exact crossRow10_27 j (by omega) h2
  · exact crossRow10_28 j (by omega) h2
  · exact crossRow10_29 j (by omega) h2
  · exact crossRow10_30 j (by omega) h2
  · exact crossRow10_31 j (by omega) h2
  · exact crossRow10_32 j (by omega) h2
  · exact crossRow10_33 j (by omega) h2
  · exact crossRow10_34 j (by omega) h2
  · exact crossRow10_35 j (by omega) h2
  · exact crossRow10_36 j (by omega) h2
  · exact crossRow10_37 j (by omega) h2
  · exact crossRow10_38 j (by omega) h2
  · exact crossRow10_39 j (by omega) h2
  · exact crossRow10_40 j (by omega) h2
  · exact crossRow10_41 j (by omega) h2
  · exact crossRow10_42 j (by omega) h2
  · exact crossRow10_43 j (by omega) h2
  · exact crossRow10_44 j (by omega) h2
  · exact crossRow10_45 j (by omega) h2
  · exact crossRow10_46 j (by omega) h2
  · exact crossRow10_47 j (by omega) h2
  · exact crossRow10_48 j (by omega) h2
  · omega

theorem thm2_n10 : Thm2Stmt 10 := by
  refine thm2_of_cover_W2 10 (by norm_num) ctx10 R8f10 R8_pos10 pd10 Wf10 XYf10 ?_ xy_ok10 ?_ ?_ ?_ area_ok10
  · intro i
    have h := pos_all10 i.val (Nat.zero_le _) i.isLt
    unfold posP10 at h
    rw [dif_pos i.isLt] at h
    exact h
  · intro i
    have h := vtx_all10 i.val (Nat.zero_le _) i.isLt
    unfold vtxP10 at h
    rw [dif_pos i.isLt] at h
    exact vtxOK_of_x h
  · intro i
    have h := cont_all10 i.val (Nat.zero_le _) i.isLt
    unfold contP10 at h
    rw [dif_pos i.isLt] at h
    exact h
  · intro i j hij
    refine ⟨sepEn10 i.val j.val, ?_⟩
    rw [sepOKW_split]
    have hc := crossAll10 i.val j.val hij j.isLt i.isLt
    unfold crossP10 at hc
    rw [dif_pos ⟨i.isLt, j.isLt⟩, Bool.and_eq_true] at hc
    have hused := hc.2
    unfold ownUsed10 at hused
    have e8 : sepEn10 i.val j.val < 8 := Nat.mod_lt _ (by norm_num)
    have ho : ownOKW FA10 (Wf10 i) (Wf10 j) (sepEn10 i.val j.val) = true := by
      by_cases h4 : sepEn10 i.val j.val < 4
      · apply ownOKW_of_lt _ _ _ h4
        have h := range4_of_all (own_all10 i.val (Nat.zero_le _) i.isLt) h4
        unfold ownPik10 at h
        rw [dif_pos ⟨i.isLt, h4⟩] at h
        rw [if_pos h4] at hused
        rw [hused] at h
        simpa using h
      · apply ownOKW_of_ge _ _ _ h4 e8
        have h := range4_of_all (own_all10 j.val (Nat.zero_le _) j.isLt) (show sepEn10 i.val j.val - 4 < 4 by omega)
        unfold ownPik10 at h
        rw [dif_pos ⟨j.isLt, (show sepEn10 i.val j.val - 4 < 4 by omega)⟩] at h
        rw [if_neg h4] at hused
        rw [hused] at h
        simpa using h
    rw [ho, hc.1]; rfl

end Erdos634.Draft.Wk73
