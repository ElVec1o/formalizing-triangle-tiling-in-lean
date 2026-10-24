import Mathlib

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemmas 3.1 and 3.2: the fan parity argument at a pi-vertex

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Sect. 3, Lemmas 3.1, 3.2, Table 2, Fig. 1), Beeson-Rosu, Zhang, Laczkovich (DCG 48 (2012)),
Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Lemma 3.1: "Let a polygon be tiled by tile (alpha, beta, gamma = 2 pi/3).  Let PQR be an (internal or boundary) segment where Q is a pi-vertex, such
that PQ is a c-edge of some tile and QR is an a- or b-edge of some tile.  Then there is a c/a or c/b segment emanating from Q."  Printed proof: Q is simple or
a star (Table 2); simple: two tiles have a c edge at Q, one lies on PQ, "that third c edge forms either a c/b or a c/a segment"; star: six c edges at Q, one on PQ,
five on internal segments, "since five is odd, one of those c edges is not paired with another c edge".
Printed Lemma 3.2: same with Q simple, PQ an a-edge, QR a b- or c-edge; conclusion an a/b or a/c segment.  Remark: "the lemma does not seem to hold if Q is not a
simple vertex".

MODEL (HONEST SCOPE).  The pi-vertex Q carries a fan of tiles `t 0, ..., t (n-1)` (the tiles with a corner at Q, in angular order on the side of the line PQR
that is filled by corners); ray `0` is `QP`, ray `n` is `QR`, ray `j` (`0 < j < n`) is shared by tile `j-1` (right edge) and tile `j` (left edge).  A tile is a
corner kind (alpha, beta or gamma = the angle at Q) with its two edges at Q, which are the two edges adjacent to that corner: alpha -> {b,c}, beta -> {a,c},
gamma -> {a,b}.  A "X/non-X segment emanating from Q" is an internal ray `j` carrying an X edge on exactly one of its two sides.  PROVED here: the parity step, for
the fans of Table 2 (simple (1,1,1), star (3,3,0)).  NOT here (named blocker): that the tiles with a corner at a vertex of a `CongruentDissection` can be ordered
into such a fan, adjacent tiles sharing a ray (the angular-order layer), and that a c/non-c internal ray extends to a maximal segment (Definition 2.1).
Printed gap: none in the parity step; the printed text takes the fan ordering for granted.  Fan realizability of the star counterexample is NOT claimed.
-/

namespace Erdos634.Draft.BeesonRF21

inductive Edge | a | b | c deriving DecidableEq, Repr
inductive Kind | al | be | ga deriving DecidableEq, Repr

/-- `adj k e e'`: `e, e'` are the two edges adjacent to the corner of kind `k` (alpha is opposite `a`, so its adjacent edges are `b, c`; etc.). -/
def adj : Kind → Edge → Edge → Prop
  | .al, e, e' => (e = .b ∧ e' = .c) ∨ (e = .c ∧ e' = .b)
  | .be, e, e' => (e = .a ∧ e' = .c) ∨ (e = .c ∧ e' = .a)
  | .ga, e, e' => (e = .a ∧ e' = .b) ∨ (e = .b ∧ e' = .a)

/-- A tile in the fan: corner kind at `Q`, edge on the left ray, edge on the right ray. -/
structure FanTile where
  kind : Kind
  left : Edge
  right : Edge
  ok : adj kind left right

/-- indicator of an edge value -/
def ind (X e : Edge) : ℕ := if e = X then 1 else 0

/-- Number of `X` edges in the first `m` tiles (both sides). -/
def xcount (t : ℕ → FanTile) (X : Edge) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (ind X (t i).left + ind X (t i).right)

/-- **Parity step.**  If ray `0` carries an `X` edge, ray `n` does not, and the total number of `X` edges of the fan is even, then some internal
ray carries an `X` edge on exactly one side. -/
theorem parity_step (t : ℕ → FanTile) (n : ℕ) (hn : 1 ≤ n) (X : Edge) (h0 : (t 0).left = X)
    (hl : (t (n - 1)).right ≠ X) (heven : Even (xcount t X n)) :
    ∃ j, 1 ≤ j ∧ j < n ∧ ¬ ((t (j - 1)).right = X ↔ (t j).left = X) := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ m, 1 ≤ m → m ≤ n → xcount t X m % 2 = (1 + ind X (t (m - 1)).right) % 2 := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      simp [xcount, ind, h0]
    | succ m hm ih =>
      have ih' := ih (by omega)
      have hj := hcon m hm (by omega)
      have hsucc : xcount t X (m + 1) = xcount t X m + (ind X (t m).left + ind X (t m).right) := by
        simp [xcount, Finset.sum_range_succ]
      have e1 : ind X (t m).left = ind X (t (m - 1)).right := by
        unfold ind
        by_cases h : (t (m - 1)).right = X
        · simp [h, hj.mp h]
        · have : ¬ (t m).left = X := fun h' => h (hj.mpr h')
          simp [h, this]
      have hm' : m + 1 - 1 = m := by omega
      rw [hm', hsucc, e1]
      omega
  have := key n hn le_rfl
  have hr : ind X (t (n - 1)).right = 0 := by simp [ind, hl]
  rw [hr] at this
  obtain ⟨k, hk⟩ := heven
  omega

/-- a tile with corner kind `alpha` or `beta` has exactly one `c` edge, a `gamma` tile none. -/
theorem c_per_tile (u : FanTile) :
    ind .c u.left + ind .c u.right = if u.kind = .ga then 0 else 1 := by
  obtain ⟨k, l, r, h⟩ := u
  cases k <;> simp [adj] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ind]

/-- a tile with corner kind `alpha` has no `a` edge, a `beta` or `gamma` tile exactly one. -/
theorem a_per_tile (u : FanTile) :
    ind .a u.left + ind .a u.right = if u.kind = .al then 0 else 1 := by
  obtain ⟨k, l, r, h⟩ := u
  cases k <;> simp [adj] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ind]

/-- number of tiles of kind `k` among the first `n` -/
def cnt (t : ℕ → FanTile) (n : ℕ) (k : Kind) : ℕ := ((Finset.range n).filter fun i => (t i).kind = k).card

theorem cnt_add (t : ℕ → FanTile) (n : ℕ) : cnt t n .al + cnt t n .be + cnt t n .ga = n := by
  unfold cnt
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i _ => by cases (t i).kind <;> simp)]
  simp

theorem xcount_c (t : ℕ → FanTile) (n : ℕ) : xcount t .c n = cnt t n .al + cnt t n .be := by
  have h1 := cnt_add t n
  unfold xcount
  rw [Finset.sum_congr rfl (fun i _ => c_per_tile (t i))]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => (t i).kind = .ga)]
  have hga : ∑ i ∈ (Finset.range n).filter (fun i => (t i).kind = .ga), (if (t i).kind = .ga then 0 else 1) = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  have hnot : ∑ i ∈ (Finset.range n).filter (fun i => ¬ (t i).kind = .ga), (if (t i).kind = .ga then 0 else 1)
      = ((Finset.range n).filter (fun i => ¬ (t i).kind = .ga)).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  rw [hga, hnot]
  have := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun i => (t i).kind = .ga)
  simp only [Finset.card_range] at this
  unfold cnt at h1 ⊢
  omega

theorem xcount_a (t : ℕ → FanTile) (n : ℕ) : xcount t .a n = cnt t n .be + cnt t n .ga := by
  have h1 := cnt_add t n
  unfold xcount
  rw [Finset.sum_congr rfl (fun i _ => a_per_tile (t i))]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => (t i).kind = .al)]
  have hal : ∑ i ∈ (Finset.range n).filter (fun i => (t i).kind = .al), (if (t i).kind = .al then 0 else 1) = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  have hnot : ∑ i ∈ (Finset.range n).filter (fun i => ¬ (t i).kind = .al), (if (t i).kind = .al then 0 else 1)
      = ((Finset.range n).filter (fun i => ¬ (t i).kind = .al)).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  rw [hal, hnot]
  have := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun i => (t i).kind = .al)
  simp only [Finset.card_range] at this
  unfold cnt at h1 ⊢
  omega

/-- The vertex types of Table 2 with angle sum `pi`: simple `(1,1,1)` and star `(3,3,0)` (counts of alpha, beta, gamma corners). -/
def PiVertexFan (t : ℕ → FanTile) (n : ℕ) : Prop :=
  (cnt t n .al = 1 ∧ cnt t n .be = 1 ∧ cnt t n .ga = 1) ∨ (cnt t n .al = 3 ∧ cnt t n .be = 3 ∧ cnt t n .ga = 0)

/-- **Lemma 3.1 (fan form).**  At a simple or star vertex, if ray `QP` carries a `c` edge and ray `QR` carries no `c` edge (an `a` or `b` edge), some internal ray
is a `c/non-c` ray, i.e. a `c/a` or `c/b` segment emanates from `Q`. -/
theorem lemma31 (t : ℕ → FanTile) (n : ℕ) (hn : 1 ≤ n) (hvt : PiVertexFan t n) (h0 : (t 0).left = .c)
    (hl : (t (n - 1)).right = .a ∨ (t (n - 1)).right = .b) :
    ∃ j, 1 ≤ j ∧ j < n ∧ (((t (j - 1)).right = .c ∧ ((t j).left = .a ∨ (t j).left = .b)) ∨
      (((t (j - 1)).right = .a ∨ (t (j - 1)).right = .b) ∧ (t j).left = .c)) := by
  have heven : Even (xcount t .c n) := by
    rw [xcount_c]
    rcases hvt with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> decide
  obtain ⟨j, hj1, hj2, hj⟩ := parity_step t n hn .c h0 (by rcases hl with h | h <;> rw [h] <;> simp) heven
  refine ⟨j, hj1, hj2, ?_⟩
  generalize (t (j - 1)).right = x at hj
  generalize (t j).left = y at hj ⊢
  cases x <;> cases y <;> simp_all

/-- **Lemma 3.2 (fan form).**  At a simple vertex, if ray `QP` carries an `a` edge and ray `QR` a `b` or `c` edge, an `a/b` or `a/c` ray is internal. -/
theorem lemma32 (t : ℕ → FanTile) (n : ℕ) (hn : 1 ≤ n)
    (hvt : cnt t n .al = 1 ∧ cnt t n .be = 1 ∧ cnt t n .ga = 1) (h0 : (t 0).left = .a)
    (hl : (t (n - 1)).right = .b ∨ (t (n - 1)).right = .c) :
    ∃ j, 1 ≤ j ∧ j < n ∧ (((t (j - 1)).right = .a ∧ ((t j).left = .b ∨ (t j).left = .c)) ∨
      (((t (j - 1)).right = .b ∨ (t (j - 1)).right = .c) ∧ (t j).left = .a)) := by
  have heven : Even (xcount t .a n) := by
    rw [xcount_a, hvt.2.1, hvt.2.2]; decide
  obtain ⟨j, hj1, hj2, hj⟩ := parity_step t n hn .a h0 (by rcases hl with h | h <;> rw [h] <;> simp) heven
  refine ⟨j, hj1, hj2, ?_⟩
  generalize (t (j - 1)).right = x at hj
  generalize (t j).left = y at hj ⊢
  cases x <;> cases y <;> simp_all

/-- the `a`-count at a star is odd, so the parity step of Lemma 3.2 does not apply (the printed Remark). -/
theorem star_a_count_odd (t : ℕ → FanTile) (n : ℕ) (h : cnt t n .al = 3 ∧ cnt t n .be = 3 ∧ cnt t n .ga = 0) :
    ¬ Even (xcount t .a n) := by
  rw [xcount_a, h.2.1, h.2.2]; decide

/-! ### Witnesses (satisfiability of the hypotheses) -/

def tA' : FanTile := ⟨.al, .c, .b, by simp [adj]⟩
def tB' : FanTile := ⟨.be, .c, .a, by simp [adj]⟩
def tG' : FanTile := ⟨.ga, .a, .b, by simp [adj]⟩

/-- simple vertex fan alpha, beta, gamma with ray 0 = `c`, ray 3 = `b`; ray 1 is `b/c`. -/
def simpleFan : ℕ → FanTile
  | 0 => tA' | 1 => tB' | _ => tG'

theorem simpleFan_hyp : PiVertexFan simpleFan 3 ∧ (simpleFan 0).left = .c ∧ (simpleFan (3 - 1)).right = .b := by
  refine ⟨Or.inl ?_, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem simpleFan_concl : ∃ j, 1 ≤ j ∧ j < 3 ∧ (((simpleFan (j - 1)).right = .c ∧ ((simpleFan j).left = .a ∨ (simpleFan j).left = .b)) ∨
      (((simpleFan (j - 1)).right = .a ∨ (simpleFan (j - 1)).right = .b) ∧ (simpleFan j).left = .c)) :=
  lemma31 simpleFan 3 (by omega) simpleFan_hyp.1 simpleFan_hyp.2.1 (Or.inr simpleFan_hyp.2.2)

/-- a simple fan satisfying the hypotheses of Lemma 3.2: ray 0 = `a`, last ray `c`. -/
def simpleFan2 : ℕ → FanTile
  | 0 => ⟨.ga, .a, .b, by simp [adj]⟩ | 1 => ⟨.al, .b, .c, by simp [adj]⟩ | _ => ⟨.be, .a, .c, by simp [adj]⟩

theorem simpleFan2_hyp : (cnt simpleFan2 3 .al = 1 ∧ cnt simpleFan2 3 .be = 1 ∧ cnt simpleFan2 3 .ga = 1) ∧
    (simpleFan2 0).left = .a ∧ (simpleFan2 (3 - 1)).right = .c := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩ <;> decide +kernel

/-- Combinatorial star fan with `a` on ray 0, no `a` on ray 6, and every internal ray paired (`c/c, a/a, c/c, b/b, c/c`): the conclusion of Lemma 3.2 fails
in the fan model at a star, as the parity count predicts (realizability as a tiling is not claimed). -/
def starFan : ℕ → FanTile
  | 0 => ⟨.be, .a, .c, by simp [adj]⟩ | 1 => ⟨.be, .c, .a, by simp [adj]⟩ | 2 => ⟨.be, .a, .c, by simp [adj]⟩
  | 3 => ⟨.al, .c, .b, by simp [adj]⟩ | 4 => ⟨.al, .b, .c, by simp [adj]⟩ | _ => ⟨.al, .c, .b, by simp [adj]⟩

theorem starFan_counterexample :
    (cnt starFan 6 .al = 3 ∧ cnt starFan 6 .be = 3 ∧ cnt starFan 6 .ga = 0) ∧ (starFan 0).left = .a ∧ (starFan 5).right = .b ∧
    ∀ j, 1 ≤ j → j < 6 → ((starFan (j - 1)).right = .a ∨ (starFan (j - 1)).right = .b ∨ (starFan (j - 1)).right = .c) ∧
      ((starFan (j - 1)).right = (starFan j).left) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j h1 h2
    refine ⟨?_, ?_⟩
    · generalize (starFan (j - 1)).right = x; cases x <;> simp
    · interval_cases j <;> rfl

#print axioms parity_step
#print axioms lemma31
#print axioms lemma32
#print axioms star_a_count_odd
#print axioms simpleFan_concl
#print axioms starFan_counterexample

end Erdos634.Draft.BeesonRF21
