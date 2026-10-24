-- Draft/LaczFormalDCG19Ear87.lean -- H2 (diagonal, part 4): `diag_G1` (loopRegion P1 ∩ loopRegion P2 ⊆ diagonal) and `diag_G3` (every point of the open diagonal has a ball inside loopRegion P).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear86

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem wind_ne_of_closure {n : ℕ} [NeZero n] (f : Fin n → Plane) (z : Plane) (hz : z ∉ edgeSetP f)
    (hcl : z ∈ closure {y | y ∉ edgeSetP f ∧ windP f y ≠ 0}) : windP f z ≠ 0 := by
  obtain ⟨ε, hε, hlc⟩ := windP_locConst f z hz
  obtain ⟨y0, ⟨_, hy0W⟩, hy0d⟩ := Metric.mem_closure_iff.mp hcl ε hε
  rw [← (hlc y0 (by rwa [dist_comm])).2]; exact hy0W

section
variable {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3)
  (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1))
include H hr hlex

theorem diag_G1 (z : Plane) (h1 : z ∈ loopRegion (P1 H)) (h2 : z ∈ loopRegion (P2 H r hr)) :
    z ∈ segment ℝ (VNL P 0) (VNL P t) := by
  by_contra hzd
  have W1 := windP1_01 H hlex
  have W2 := windP2_01 H r hr hlex
  have WP := windP_P_01 P H.hm H.hA hlex
  set N0 := edgeSetP P.v ∪ segment ℝ (VNL P 0) (VNL P t) with hN0
  have hsum : ∀ y, y ∉ N0 → windP P.v y = windP (P1 H).v y + windP (P2 H r hr).v y := fun y hy =>
    windP_split H r hr y (fun h => hy (Or.inr h))
  have hF : ∀ y, y ∉ N0 → windP P.v y ≤ 1 := fun y hy => by
    rcases WP y (fun h => hy (Or.inl h)) with h | h <;> rw [h] <;> norm_num
  have hN01 : N0 ⊆ edgeSetP (P1 H).v ∪ edgeSetP (P2 H r hr).v := by
    intro y hy
    rcases hy with hy | hy
    · exact dsplit_e3 H r hr y hy
    · exact Or.inl (dsplit_d1 H r hr y hy).1
  by_cases hzE : z ∈ edgeSetP P.v
  · rcases dsplit_e3 H r hr z hzE with ha | hb
    · have hzb : z ∉ edgeSetP (P2 H r hr).v := fun h => hzd (edge1_inter_edge2 H r hr z ha h)
      exact overlap_aux (P1 H) (P1_inj H) W1 (P2 H r hr) W2 (windP P.v) N0 hN01 hsum hF z ha hzb h2
    · have hza : z ∉ edgeSetP (P1 H).v := fun h => hzd (edge1_inter_edge2 H r hr z h hb)
      refine overlap_aux (P2 H r hr) (P2_inj H r hr) W2 (P1 H) W1 (windP P.v) N0 ?_ ?_ hF z hb hza h1
      · intro y hy; rcases hN01 hy with h | h
        · exact Or.inr h
        · exact Or.inl h
      · intro y hy; rw [hsum y hy, add_comm]
  · have hzN : z ∉ N0 := fun h => by rcases h with h | h; exact hzE h; exact hzd h
    have hz1 : z ∉ edgeSetP (P1 H).v := fun h => hzN (by rcases dsplit_e1 H r hr z h with h' | h'; exact Or.inl h'; exact Or.inr h')
    have hz2 : z ∉ edgeSetP (P2 H r hr).v := fun h => hzN (by rcases dsplit_e2 H r hr z h with h' | h'; exact Or.inl h'; exact Or.inr h')
    have w1 := wind_ne_of_closure _ z hz1 h1
    have w2 := wind_ne_of_closure _ z hz2 h2
    have e1 : windP (P1 H).v z = 1 := (W1 z hz1).resolve_left w1
    have e2 : windP (P2 H r hr).v z = 1 := (W2 z hz2).resolve_left w2
    exact split_disjoint_wind H r hr hlex z hzE hzd ⟨e1, e2⟩

end

end Erdos634.Draft.LaczFormal4E
