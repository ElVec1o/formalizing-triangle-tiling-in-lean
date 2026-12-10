import Erdos634.Draft.Wk36C1

/-!
# Wk36C2: the hexagon and its three parallelograms in skew coordinates (DCG 48 (2012), Theorem 2.1 (vi) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (vi), existence proof pp. 335-336: "`A` can be decomposed into three
parallelograms of sides `a_1, a_2`; `a_3, a_1`; and `a_2, a_3`").

With `V0 = P.v 0`, `u, w` from `hex_edges` and `s_i = P.side i`, the vertices in skew coordinates `(p, q)` are
`V0 (0,0), V1 (s0,0), V2 (s0,s1), V3 (s0-s2, s1+s2), V4 (-s2, s1+s2), V5 (-s2, s2)` (`HexPQ`).
* `hex_mem`: `pq p q ∈ P.carrier` iff six linear inequalities.
* `SA_iff, SB_iff, SC_iff`: the three parallelograms `piece V1 V2 V3`, `piece V3 V4 V5`, `piece V5 V0 V1` (centre `O = V1 + V3 - V2`) are the sets
  `{s0 <= p+q <= s0+s1, s0-s2 <= p <= s0}`, `{-s2 <= p <= s0-s2, s2 <= q <= s1+s2}`, `{0 <= q <= s2, 0 <= p+q <= s0}`.
* `hex_cover`: the hexagon carrier is the union of the three pieces; `disj_AB, disj_AC, disj_BC`: their interiors are pairwise disjoint.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.Wk36

theorem cond_iff {u w : Plane} (hK : 0 < cross2 u w) (V0 X Y x : Plane) (a b a' b' p q c L : ℝ) (hc : 0 < c)
    (hX : X = pq V0 u w a b) (hY : Y = pq V0 u w a' b') (hx : x = pq V0 u w p q)
    (h : (a' - a) * (q - b) - (b' - b) * (p - a) = c * L) : 0 ≤ cross2 (Y - X) (x - X) ↔ 0 ≤ L := by
  rw [cond_pq V0 X Y x a b a' b' p q hX hY hx, h]
  have : c * L * cross2 u w = (cross2 u w * c) * L := by ring
  rw [this]
  exact mul_nonneg_iff_of_pos_left (mul_pos hK hc)

/-- the polygon's carrier as six explicit half-planes. -/
theorem carrier_iff6 (P : ConvPoly 6) (x : Plane) :
    x ∈ P.carrier ↔ 0 ≤ cross2 (P.v 1 - P.v 0) (x - P.v 0) ∧ 0 ≤ cross2 (P.v 2 - P.v 1) (x - P.v 1) ∧
      0 ≤ cross2 (P.v 3 - P.v 2) (x - P.v 2) ∧ 0 ≤ cross2 (P.v 4 - P.v 3) (x - P.v 3) ∧
      0 ≤ cross2 (P.v 5 - P.v 4) (x - P.v 4) ∧ 0 ≤ cross2 (P.v 0 - P.v 5) (x - P.v 5) := by
  unfold ConvPoly.carrier
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i
    exacts [h0, h1, h2, h3, h4, h5]

/-- the data of a hexagon in skew coordinates. -/
structure HexPQ (P : ConvPoly 6) (V0 u w : Plane) (s0 s1 s2 : ℝ) : Prop where
  hK : 0 < cross2 u w
  h0 : 0 < s0
  h1 : 0 < s1
  h2 : 0 < s2
  v0 : P.v 0 = pq V0 u w 0 0
  v1 : P.v 1 = pq V0 u w s0 0
  v2 : P.v 2 = pq V0 u w s0 s1
  v3 : P.v 3 = pq V0 u w (s0 - s2) (s1 + s2)
  v4 : P.v 4 = pq V0 u w (-s2) (s1 + s2)
  v5 : P.v 5 = pq V0 u w (-s2) s2

theorem hexPQ_of (P : ConvPoly 6) (u w : Plane) (hK : 0 < cross2 u w)
    (e1 : P.v 1 - P.v 0 = P.side 0 • u) (e2 : P.v 2 - P.v 1 = P.side 1 • w) (e3 : P.v 3 - P.v 2 = P.side 2 • (w - u))
    (e4 : P.v 4 - P.v 3 = (-P.side 0) • u) (e5 : P.v 5 - P.v 4 = (-P.side 1) • w) :
    ∃ V0 : Plane, HexPQ P V0 u w (P.side 0) (P.side 1) (P.side 2) := by
  have g1 : P.v 1 = P.v 0 + P.side 0 • u := by rw [← e1]; abel
  have g2 : P.v 2 = P.v 1 + P.side 1 • w := by rw [← e2]; abel
  have g3 : P.v 3 = P.v 2 + P.side 2 • (w - u) := by rw [← e3]; abel
  have g4 : P.v 4 = P.v 3 + (-P.side 0) • u := by rw [← e4]; abel
  have g5 : P.v 5 = P.v 4 + (-P.side 1) • w := by rw [← e5]; abel
  refine ⟨P.v 0, hK, Erdos634.Laczkovich9z3.side_pos P 0, Erdos634.Laczkovich9z3.side_pos P 1,
    Erdos634.Laczkovich9z3.side_pos P 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pq; module
  · unfold pq; rw [g1]; module
  · unfold pq; rw [g2, g1]
  · unfold pq; rw [g3, g2, g1]; module
  · unfold pq; rw [g4, g3, g2, g1]; module
  · unfold pq; rw [g5, g4, g3, g2, g1]; module

section hex
variable {P : ConvPoly 6} {V0 u w : Plane} {s0 s1 s2 : ℝ}

theorem hex_mem (H : HexPQ P V0 u w s0 s1 s2) (p q : ℝ) :
    pq V0 u w p q ∈ P.carrier ↔ 0 ≤ q ∧ 0 ≤ s0 - p ∧ 0 ≤ s0 + s1 - p - q ∧ 0 ≤ s1 + s2 - q ∧ 0 ≤ p + s2 ∧ 0 ≤ p + q := by
  rw [carrier_iff6]
  exact and_congr (cond_iff H.hK V0 _ _ _ 0 0 s0 0 p q s0 q H.h0 H.v0 H.v1 rfl (by ring))
    (and_congr (cond_iff H.hK V0 _ _ _ s0 0 s0 s1 p q s1 (s0 - p) H.h1 H.v1 H.v2 rfl (by ring))
    (and_congr (cond_iff H.hK V0 _ _ _ s0 s1 (s0 - s2) (s1 + s2) p q s2 (s0 + s1 - p - q) H.h2 H.v2 H.v3 rfl (by ring))
    (and_congr (cond_iff H.hK V0 _ _ _ (s0 - s2) (s1 + s2) (-s2) (s1 + s2) p q s0 (s1 + s2 - q) H.h0 H.v3 H.v4 rfl (by ring))
    (and_congr (cond_iff H.hK V0 _ _ _ (-s2) (s1 + s2) (-s2) s2 p q s1 (p + s2) H.h1 H.v4 H.v5 rfl (by ring))
      (cond_iff H.hK V0 _ _ _ (-s2) s2 0 0 p q s2 (p + q) H.h2 H.v5 H.v0 rfl (by ring))))))

/-- a parallelogram with three consecutive vertices `X, Y, Z` (the fourth is `X + Z - Y`). -/
def piece (X Y Z : Plane) : Set Plane := pgramSet X (Y - X) (Z - Y)

theorem SA_iff (H : HexPQ P V0 u w s0 s1 s2) (p q : ℝ) :
    pq V0 u w p q ∈ piece (P.v 1) (P.v 2) (P.v 3) ↔
      ((0 ≤ p + q - s0 ∧ p + q - s0 ≤ s1) ∧ (0 ≤ s0 - p ∧ s0 - p ≤ s2)) := by
  unfold piece
  rw [H.v1, H.v2, H.v3, pq_sub, pq_sub]
  exact pgram_pq_lin rfl H.hK V0 _ _ _ _ _ _ p q s2 s1 _ _ _ _ H.h2 H.h1 (by nlinarith [mul_pos H.h1 H.h2])
    (by ring) (by ring) (by ring) (by ring)

theorem SB_iff (H : HexPQ P V0 u w s0 s1 s2) (p q : ℝ) :
    pq V0 u w p q ∈ piece (P.v 3) (P.v 4) (P.v 5) ↔
      ((0 ≤ s0 - s2 - p ∧ s0 - s2 - p ≤ s0) ∧ (0 ≤ s1 + s2 - q ∧ s1 + s2 - q ≤ s1)) := by
  unfold piece
  rw [H.v3, H.v4, H.v5, pq_sub, pq_sub]
  exact pgram_pq_lin rfl H.hK V0 _ _ _ _ _ _ p q s1 s0 _ _ _ _ H.h1 H.h0 (by nlinarith [mul_pos H.h0 H.h1])
    (by ring) (by ring) (by ring) (by ring)

theorem SC_iff (H : HexPQ P V0 u w s0 s1 s2) (p q : ℝ) :
    pq V0 u w p q ∈ piece (P.v 5) (P.v 0) (P.v 1) ↔
      ((0 ≤ s2 - q ∧ s2 - q ≤ s2) ∧ (0 ≤ p + q ∧ p + q ≤ s0)) := by
  unfold piece
  rw [H.v5, H.v0, H.v1, pq_sub, pq_sub]
  exact pgram_pq_lin rfl H.hK V0 _ _ _ _ _ _ p q s0 s2 _ _ _ _ H.h0 H.h2 (by nlinarith [mul_pos H.h0 H.h2])
    (by ring) (by ring) (by ring) (by ring)

theorem hex_cover (H : HexPQ P V0 u w s0 s1 s2) :
    P.carrier = piece (P.v 1) (P.v 2) (P.v 3) ∪ piece (P.v 3) (P.v 4) (P.v 5) ∪ piece (P.v 5) (P.v 0) (P.v 1) := by
  ext x
  obtain ⟨p, q, hx⟩ := exists_pq H.hK V0 x
  subst hx
  rw [hex_mem H, Set.mem_union, Set.mem_union, SA_iff H, SB_iff H, SC_iff H]
  have a0 := H.h0
  have a1 := H.h1
  have a2 := H.h2
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rcases le_or_gt q s2 with hq | hq
    · rcases le_or_gt (p + q) s0 with hs | hs
      · exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, hs⟩
      · exact Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · rcases le_or_gt p (s0 - s2) with hp | hp
      · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      · exact Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  · rintro ((⟨⟨b1, b2⟩, b3, b4⟩ | ⟨⟨b1, b2⟩, b3, b4⟩) | ⟨⟨b1, b2⟩, b3, b4⟩)
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem comb_ne_zero {u w : Plane} (hK : 0 < cross2 u w) (α β : ℝ) (h : α ≠ 0 ∨ β ≠ 0) : α • u + β • w ≠ 0 := by
  intro h0
  have h1 := cross_pq u w α β 0 1
  have h2 := cross_pq u w 1 0 α β
  rw [h0] at h1
  rw [h0] at h2
  have z1 : cross2 (0 : Plane) ((0 : ℝ) • u + (1 : ℝ) • w) = 0 := by simp [cross2]
  have z2 : cross2 ((1 : ℝ) • u + (0 : ℝ) • w) (0 : Plane) = 0 := by simp [cross2]
  have hKne := hK.ne'
  rw [z1] at h1
  rw [z2] at h2
  rcases h with h | h
  · apply h
    have e : α * 1 - β * 0 = 0 := by
      rcases mul_eq_zero.mp h1.symm with h' | h'
      · exact h'
      · exact absurd h' hKne
    linarith
  · apply h
    have e : (1 : ℝ) * β - 0 * α = 0 := by
      rcases mul_eq_zero.mp h2.symm with h' | h'
      · exact h'
      · exact absurd h' hKne
    linarith

theorem sep_pq {u w : Plane} (hK : 0 < cross2 u w) (V0 : Plane) (α β : ℝ) (hαβ : α ≠ 0 ∨ β ≠ 0) (S T : Set Plane) (r : ℝ)
    (hS : ∀ p q, pq V0 u w p q ∈ S → α * q - β * p ≤ r) (hT : ∀ p q, pq V0 u w p q ∈ T → r ≤ α * q - β * p) :
    Disjoint (interior S) (interior T) := by
  refine cross_sep V0 (α • u + β • w) (comb_ne_zero hK α β hαβ) (r * cross2 u w) ?_ ?_
  · intro x hx
    obtain ⟨p, q, hxp⟩ := exists_pq hK V0 x
    subst hxp
    have e : pq V0 u w p q - V0 = p • u + q • w := by unfold pq; module
    rw [e, cross_pq]
    exact mul_le_mul_of_nonneg_right (hS p q hx) hK.le
  · intro x hx
    obtain ⟨p, q, hxp⟩ := exists_pq hK V0 x
    subst hxp
    have e : pq V0 u w p q - V0 = p • u + q • w := by unfold pq; module
    rw [e, cross_pq]
    exact mul_le_mul_of_nonneg_right (hT p q hx) hK.le

theorem disj_AB (H : HexPQ P V0 u w s0 s1 s2) :
    Disjoint (interior (piece (P.v 1) (P.v 2) (P.v 3))) (interior (piece (P.v 3) (P.v 4) (P.v 5))) := by
  refine (sep_pq H.hK V0 0 (-1) (Or.inr (by norm_num)) (piece (P.v 3) (P.v 4) (P.v 5)) (piece (P.v 1) (P.v 2) (P.v 3)) (s0 - s2) ?_ ?_).symm
  · intro p q hm
    rw [SB_iff H] at hm
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hm
    linarith
  · intro p q hm
    rw [SA_iff H] at hm
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hm
    linarith

theorem disj_AC (H : HexPQ P V0 u w s0 s1 s2) :
    Disjoint (interior (piece (P.v 1) (P.v 2) (P.v 3))) (interior (piece (P.v 5) (P.v 0) (P.v 1))) := by
  refine (sep_pq H.hK V0 1 (-1) (Or.inl (by norm_num)) (piece (P.v 5) (P.v 0) (P.v 1)) (piece (P.v 1) (P.v 2) (P.v 3)) s0 ?_ ?_).symm
  · intro p q hm
    rw [SC_iff H] at hm
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hm
    linarith
  · intro p q hm
    rw [SA_iff H] at hm
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hm
    linarith

theorem disj_BC (H : HexPQ P V0 u w s0 s1 s2) :
    Disjoint (interior (piece (P.v 3) (P.v 4) (P.v 5))) (interior (piece (P.v 5) (P.v 0) (P.v 1))) := by
  refine (sep_pq H.hK V0 1 0 (Or.inl (by norm_num)) (piece (P.v 5) (P.v 0) (P.v 1)) (piece (P.v 3) (P.v 4) (P.v 5)) s2 ?_ ?_).symm
  · intro p q hm
    rw [SC_iff H] at hm
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hm
    linarith
  · intro p q hm
    rw [SB_iff H] at hm
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hm
    linarith

end hex

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.hex_cover
#print axioms Erdos634.Draft.Wk36.disj_AB
#print axioms Erdos634.Draft.Wk36.disj_AC
#print axioms Erdos634.Draft.Wk36.disj_BC
#print axioms Erdos634.Draft.Wk36.hexPQ_of
