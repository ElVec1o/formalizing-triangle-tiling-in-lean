import Erdos634.Draft.Wk58C

/-!
# Wk58D: the triangle piece: `n^2` cells in a frame, defect `[V] - [V + n u]` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "we can dissect each `Delta_i` into `p_i^2` congruent triangles similar to `Delta_1`");
the unit-cell cover is `Wk43E2.cover_R` (reused unchanged).

`ld_tri`: the triangle `{V + p u + q w : p, q >= 0, p + q <= n}` (`n >= 1`) is a labelled dissection by `n^2` cells (up/down), slots `(alpha, beta, gamma)` = vertices
`(0, 1, 2)` of every tile, with defect `#alpha - #beta = [V = X] - [V + n u = X]`.  The defect is computed by telescoping row sums (no counting of lattice points).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43

namespace Erdos634.Draft.Wk58

open Classical in
/-- the indicator of the lattice point `(a, b)` (natural coordinates) at `X`. -/
noncomputable def fX (u w V X : Plane) (a b : ℕ) : ℤ := if pq V u w (a : ℝ) (b : ℝ) = X then 1 else 0

def upC (a b : ℕ) : Bool × ℤ × ℤ := (false, (a : ℤ), (b : ℤ))
def dnC (a b : ℕ) : Bool × ℤ × ℤ := (true, (a : ℤ), (b : ℤ))

/-- the cells of the triangle of side `n`: up cells `a + b <= n - 1`, down cells `a + b <= n - 2`. -/
def triSet (n : ℕ) : Finset (Bool × ℤ × ℤ) :=
  ((Finset.range n).biUnion fun b => (Finset.range (n - b)).image (fun a => upC a b)) ∪
  ((Finset.range n).biUnion fun b => (Finset.range (n - 1 - b)).image (fun a => dnC a b))

theorem mem_triSet (n : ℕ) (c : Bool × ℤ × ℤ) :
    c ∈ triSet n ↔ (c.1 = false ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2 ∧ c.2.1 + c.2.2 + 1 ≤ n) ∨
      (c.1 = true ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2 ∧ c.2.1 + c.2.2 + 2 ≤ n) := by
  obtain ⟨t, a, b⟩ := c
  simp only [triSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, upC, dnC]
  constructor
  · rintro (⟨b', hb', a', ha', h⟩ | ⟨b', hb', a', ha', h⟩)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      left; refine ⟨rfl, by positivity, by positivity, ?_⟩
      have : a' + b' + 1 ≤ n := by omega
      exact_mod_cast this
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      right; refine ⟨rfl, by positivity, by positivity, ?_⟩
      have : a' + b' + 2 ≤ n := by omega
      exact_mod_cast this
  · rintro (⟨h1, ha, hb, hs⟩ | ⟨h1, ha, hb, hs⟩)
    · subst h1
      obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
      obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
      left
      refine ⟨b', by omega, a', by omega, rfl⟩
    · subst h1
      obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
      obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
      right
      refine ⟨b', by omega, a', by omega, rfl⟩

theorem dcell_up {u w : Plane} (V X : Plane) (a b : ℕ) :
    dcell u w V 1 (upC a b) X = fX u w V X a b - fX u w V X (a + 1) b := by
  have e0 : ((1 : Equiv.Perm (Fin 3)).symm 0) = 0 := rfl
  have e1 : ((1 : Equiv.Perm (Fin 3)).symm 1) = 1 := rfl
  unfold dcell fX upC sPt svert
  simp only [e0, e1]
  simp

theorem dcell_dn {u w : Plane} (V X : Plane) (a b : ℕ) :
    dcell u w V 1 (dnC a b) X = fX u w V X (a + 1) (b + 1) - fX u w V X a (b + 1) := by
  have e0 : ((1 : Equiv.Perm (Fin 3)).symm 0) = 0 := rfl
  have e1 : ((1 : Equiv.Perm (Fin 3)).symm 1) = 1 := rfl
  unfold dcell fX dnC sPt svert
  simp only [e0, e1]
  simp

theorem sum_triSet {u w : Plane} (V X : Plane) (n : ℕ) :
    ∑ c ∈ triSet n, dcell u w V 1 c X = fX u w V X 0 0 - fX u w V X n 0 := by
  have hdisj : Disjoint ((Finset.range n).biUnion fun b => (Finset.range (n - b)).image (fun a => upC a b))
      ((Finset.range n).biUnion fun b => (Finset.range (n - 1 - b)).image (fun a => dnC a b)) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_biUnion, Finset.mem_image, upC, dnC] at hc hc'
    obtain ⟨b, -, a, -, rfl⟩ := hc
    obtain ⟨b', -, a', -, h⟩ := hc'
    simp at h
  unfold triSet
  rw [Finset.sum_union hdisj]
  have hU : ∑ c ∈ (Finset.range n).biUnion (fun b => (Finset.range (n - b)).image (fun a => upC a b)), dcell u w V 1 c X =
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range (n - b), (fX u w V X a b - fX u w V X (a + 1) b) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun a _ => dcell_up V X a b
      · intro a _ a' _ h
        simp [upC] at h
        exact h
    · intro b _ b' _ hbb'
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc hc'
      simp only [Finset.mem_image, upC] at hc hc'
      obtain ⟨a, -, rfl⟩ := hc
      obtain ⟨a', -, h⟩ := hc'
      simp at h
      exact hbb' (by exact_mod_cast h.2.symm)
  have hD : ∑ c ∈ (Finset.range n).biUnion (fun b => (Finset.range (n - 1 - b)).image (fun a => dnC a b)), dcell u w V 1 c X =
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range (n - 1 - b), (fX u w V X (a + 1) (b + 1) - fX u w V X a (b + 1)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun a _ => dcell_dn V X a b
      · intro a _ a' _ h
        simp [dnC] at h
        exact h
    · intro b _ b' _ hbb'
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc hc'
      simp only [Finset.mem_image, dnC] at hc hc'
      obtain ⟨a, -, rfl⟩ := hc
      obtain ⟨a', -, h⟩ := hc'
      simp at h
      exact hbb' (by exact_mod_cast h.2.symm)
  rw [hU, hD]
  have r1 : ∀ b ∈ Finset.range n, ∑ a ∈ Finset.range (n - b), (fX u w V X a b - fX u w V X (a + 1) b) =
      fX u w V X 0 b - fX u w V X (n - b) b := fun b _ =>
    Finset.sum_range_sub' (fun a => fX u w V X a b) (n - b)
  have r2 : ∀ b ∈ Finset.range n, ∑ a ∈ Finset.range (n - 1 - b), (fX u w V X (a + 1) (b + 1) - fX u w V X a (b + 1)) =
      fX u w V X (n - 1 - b) (b + 1) - fX u w V X 0 (b + 1) := fun b _ =>
    Finset.sum_range_sub (fun a => fX u w V X a (b + 1)) (n - 1 - b)
  rw [Finset.sum_congr rfl r1, Finset.sum_congr rfl r2, ← Finset.sum_add_distrib]
  have t1 : ∀ b ∈ Finset.range n, (fX u w V X 0 b - fX u w V X (n - b) b) + (fX u w V X (n - 1 - b) (b + 1) - fX u w V X 0 (b + 1)) =
      (fX u w V X 0 b - fX u w V X 0 (b + 1)) + (fX u w V X (n - (b + 1)) (b + 1) - fX u w V X (n - b) b) := by
    intro b _
    have : n - 1 - b = n - (b + 1) := by omega
    rw [this]; ring
  rw [Finset.sum_congr rfl t1, Finset.sum_add_distrib]
  rw [Finset.sum_range_sub' (fun b => fX u w V X 0 b) n,
    Finset.sum_range_sub (fun b => fX u w V X (n - b) b) n]
  simp

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.sum_triSet
#print axioms Erdos634.Draft.Wk58.mem_triSet
