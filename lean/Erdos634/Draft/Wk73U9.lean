import Erdos634.Draft.Wk73S910

/-!
# Wk73U9: DCG 19 Theorem 2 for `n = 9`: `thm2_n9 : Thm2Stmt 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Statement `Thm2Stmt 9` (`Wk56A`): for every `ρ > 0` the regular `9`-gon of apothem `ρ` is a union, with pairwise disjoint interiors, of finitely many pairwise similar symmetric trapezoids of ONE model `(c, b, h)`.  Proved by `thm2_of_cover_W2` (Wk73H, the cover argument of Wk72J with own/cross tests) over the lazy algebra `fastAlg TW9`.  Not claimed: the bridge `s(R_n) = ∞` (Prop 1).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

set_option maxHeartbeats 0

theorem vtx_all9 : ∀ j, 0 ≤ j → j < 36 → vtxP9 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range vtxc9_0 vtxc9_1) vtxc9_2) vtxc9_3) vtxc9_4) vtxc9_5) vtxc9_6) vtxc9_7) vtxc9_8) vtxc9_9) vtxc9_10) vtxc9_11) vtxc9_12) vtxc9_13) vtxc9_14) vtxc9_15) vtxc9_16) vtxc9_17)

theorem cont_all9 : ∀ j, 0 ≤ j → j < 36 → contP9 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range contc9_0 contc9_1) contc9_2) contc9_3) contc9_4) contc9_5) contc9_6) contc9_7) contc9_8)

theorem own_all9 : ∀ j, 0 ≤ j → j < 36 → (List.range 4).all (fun k => ownPik9 j k) = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range ownc9_0 ownc9_1) ownc9_2) ownc9_3) ownc9_4) ownc9_5) ownc9_6) ownc9_7) ownc9_8) ownc9_9) ownc9_10) ownc9_11) ownc9_12) ownc9_13) ownc9_14) ownc9_15) ownc9_16) ownc9_17) ownc9_18) ownc9_19) ownc9_20) ownc9_21) ownc9_22) ownc9_23) ownc9_24) ownc9_25) ownc9_26) ownc9_27) ownc9_28) ownc9_29) ownc9_30) ownc9_31) ownc9_32) ownc9_33) ownc9_34) ownc9_35)

theorem crossAll9 : ∀ i j : ℕ, i + 1 ≤ j → j < 36 → i < 36 → crossP9 i j = true := by
  intro i j h1 h2 h3
  interval_cases i
  · exact crossRow9_0 j (by omega) h2
  · exact crossRow9_1 j (by omega) h2
  · exact crossRow9_2 j (by omega) h2
  · exact crossRow9_3 j (by omega) h2
  · exact crossRow9_4 j (by omega) h2
  · exact crossRow9_5 j (by omega) h2
  · exact crossRow9_6 j (by omega) h2
  · exact crossRow9_7 j (by omega) h2
  · exact crossRow9_8 j (by omega) h2
  · exact crossRow9_9 j (by omega) h2
  · exact crossRow9_10 j (by omega) h2
  · exact crossRow9_11 j (by omega) h2
  · exact crossRow9_12 j (by omega) h2
  · exact crossRow9_13 j (by omega) h2
  · exact crossRow9_14 j (by omega) h2
  · exact crossRow9_15 j (by omega) h2
  · exact crossRow9_16 j (by omega) h2
  · exact crossRow9_17 j (by omega) h2
  · exact crossRow9_18 j (by omega) h2
  · exact crossRow9_19 j (by omega) h2
  · exact crossRow9_20 j (by omega) h2
  · exact crossRow9_21 j (by omega) h2
  · exact crossRow9_22 j (by omega) h2
  · exact crossRow9_23 j (by omega) h2
  · exact crossRow9_24 j (by omega) h2
  · exact crossRow9_25 j (by omega) h2
  · exact crossRow9_26 j (by omega) h2
  · exact crossRow9_27 j (by omega) h2
  · exact crossRow9_28 j (by omega) h2
  · exact crossRow9_29 j (by omega) h2
  · exact crossRow9_30 j (by omega) h2
  · exact crossRow9_31 j (by omega) h2
  · exact crossRow9_32 j (by omega) h2
  · exact crossRow9_33 j (by omega) h2
  · exact crossRow9_34 j (by omega) h2
  · omega

theorem thm2_n9 : Thm2Stmt 9 := by
  refine thm2_of_cover_W3 9 (by norm_num) ctx9 R8f9 R8_pos9 pd9 Wf9 XYf9 ?_ xy_ok9 ?_ ?_ ?_
    (areaR_of_ring ctx9 9 (3 + 1) (by norm_num) R8f9 pd9 (by norm_num) ringEq_all9 area_ring9)
  · intro i
    have hr := ringEq_all9 i.val i.isLt
    have e := lam_ring FA9 pd9 9 i.val hr
    have hp := posRing9
    rw [List.all_eq_true] at hp
    have hp' := hp (i.val / 9) (List.mem_range.mpr (by have := i.isLt; omega))
    rw [← ev_lamN_eq FA9 pd9 i, e]
    exact FA9.pos_sound hp'
  · intro i
    have h := vtx_all9 i.val (Nat.zero_le _) i.isLt
    unfold vtxP9 at h
    rw [dif_pos i.isLt] at h
    exact vtxOK_of_x h
  · intro i
    have h := cont_all9 i.val (Nat.zero_le _) i.isLt
    unfold contP9 at h
    rw [dif_pos i.isLt] at h
    exact h
  · intro i j hij
    refine ⟨sepEn9 i.val j.val, ?_⟩
    rw [sepOKW_split]
    have hc := crossAll9 i.val j.val hij j.isLt i.isLt
    unfold crossP9 at hc
    rw [dif_pos ⟨i.isLt, j.isLt⟩, Bool.and_eq_true] at hc
    have hused := hc.2
    unfold ownUsed9 at hused
    have e8 : sepEn9 i.val j.val < 8 := Nat.mod_lt _ (by norm_num)
    have ho : ownOKW FA9 (Wf9 i) (Wf9 j) (sepEn9 i.val j.val) = true := by
      by_cases h4 : sepEn9 i.val j.val < 4
      · apply ownOKW_of_lt _ _ _ h4
        have h := range4_of_all (own_all9 i.val (Nat.zero_le _) i.isLt) h4
        unfold ownPik9 at h
        rw [dif_pos ⟨i.isLt, h4⟩] at h
        rw [if_pos h4] at hused
        rw [hused] at h
        simpa using h
      · apply ownOKW_of_ge _ _ _ h4 e8
        have h := range4_of_all (own_all9 j.val (Nat.zero_le _) j.isLt) (show sepEn9 i.val j.val - 4 < 4 by omega)
        unfold ownPik9 at h
        rw [dif_pos ⟨j.isLt, (show sepEn9 i.val j.val - 4 < 4 by omega)⟩] at h
        rw [if_neg h4] at hused
        rw [hused] at h
        simpa using h
    rw [ho, hc.1]; rfl

end Erdos634.Draft.Wk73
