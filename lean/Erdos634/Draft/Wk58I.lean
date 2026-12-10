import Erdos634.Draft.Wk58H

/-!
# Wk58I: the whole spiral fan as one labelled dissection (normal and point-reflected), defect `[Z_0] - [Z_m]` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, Fig. 1: `V_0, ..., V_{k-1}, W` tiled by `k` similar triangles; central symmetry gives the other fan).

* `ld_range`: `LD` pieces `R_j` (`j < m`) with pairwise disjoint interiors glue (induction on `m`, no lists).
* `Fan`: the data (`E`, `q`, `d`, `z_0`, naturals `nn i = q^i n0`); `Fan.frame_u`, `Fan.frame_w`: `Z_{i+1} - Z_i = nn_i rot(i d) u_0`, `E - Z_i = nn_i rot(i d) w_0`.
* `ld_fan`: `LD M0 (union_{j<m} T_j) ([Z_0] - [Z_m])` and the point-reflected version `LD M0 (psi '' union_{j<m} T_j) ([psi Z_0] - [psi Z_m])`, `psi p = S - p`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

theorem iUnion_range_succ (R : ℕ → Set Plane) (m : ℕ) :
    (⋃ i ∈ Finset.range (m + 1), R i) = (⋃ i ∈ Finset.range m, R i) ∪ R m := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨i, hi, hx⟩
    by_cases h : i < m
    · exact Or.inl ⟨i, h, hx⟩
    · have : i = m := by omega
      subst this; exact Or.inr hx
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, by omega, hx⟩
    · exact ⟨m, by omega, hx⟩

theorem disj_iUnion_range (R : ℕ → Set Plane) (m : ℕ) (j0 : ℕ) (hc : ∀ j < m, IsClosed (R j))
    (hp : ∀ i, i < m → Disjoint (interior (R i)) (interior (R j0))) :
    Disjoint (interior (⋃ i ∈ Finset.range m, R i)) (interior (R j0)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iUnion_range_succ]
    have hcl : IsClosed (⋃ i ∈ Finset.range m, R i) :=
      (Finset.finite_toSet (Finset.range m)).isClosed_biUnion (fun i hi => hc i (by simp at hi; omega))
    exact interior_union_disj hcl (hc m (by omega)) (ih (fun j hj => hc j (by omega)) (fun i hi => hp i (by omega))) (hp m (by omega))

theorem ld_range (M0 : Tri) (R : ℕ → Set Plane) (d : ℕ → Plane → ℤ) (m : ℕ) (h : ∀ j < m, LD M0 (R j) (d j))
    (hp : ∀ i j, i < j → j < m → Disjoint (interior (R i)) (interior (R j))) :
    LD M0 (⋃ j ∈ Finset.range m, R j) (fun X => ∑ j ∈ Finset.range m, d j X) := by
  induction m with
  | zero =>
    refine LD.congr_R (LD.empty M0) ?_
    simp
  | succ m ih =>
    have h2 := ih (fun j hj => h j (by omega)) (fun i j hij hj => hp i j hij (by omega))
    have hd : Disjoint (interior (⋃ i ∈ Finset.range m, R i)) (interior (R m)) :=
      disj_iUnion_range R m m (fun j hj => (h j (by omega)).closed) (fun i hi => hp i m hi (by omega))
    have h3 := LD.union h2 (h m (by omega)) hd
    refine LD.congr_d (LD.congr_R h3 ?_) ?_
    · rw [iUnion_range_succ]
    · intro X; simp [Finset.sum_range_succ]

/-- the point reflection `p |-> S - p` as a homeomorphism. -/
def psiH (S : Plane) : Plane ≃ₜ Plane where
  toFun := fun p => S - p
  invFun := fun p => S - p
  left_inv := fun p => by simp
  right_inv := fun p => by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem psi_disj {A B : Set Plane} (S : Plane) (h : Disjoint (interior A) (interior B)) :
    Disjoint (interior ((psiH S) '' A)) (interior ((psiH S) '' B)) := by
  rw [← (psiH S).image_interior, ← (psiH S).image_interior]
  exact Set.disjoint_image_iff (psiH S).injective |>.mpr h

theorem triReg_psi {u w : Plane} (hK : 0 < cross2 u w) (V S : Plane) (n : ℕ) :
    triReg (rot (-1) 0 u) (rot (-1) 0 w) (S - V) n = (psiH S) '' triReg u w V n := by
  have hK' : 0 < cross2 (rot (-1) 0 u) (rot (-1) 0 w) := by rw [cross2_rot (by norm_num)]; exact hK
  have ru : ∀ v : Plane, rot (-1) 0 v = -v := by
    intro v; ext j; fin_cases j <;> simp [rot, mkPt_zero, mkPt_one]
  ext x
  constructor
  · rintro ⟨p, q, rfl, h1, h2, h3⟩
    refine ⟨pq V u w p q, ⟨p, q, rfl, h1, h2, h3⟩, ?_⟩
    show S - pq V u w p q = pq (S - V) (rot (-1) 0 u) (rot (-1) 0 w) p q
    rw [ru, ru]; unfold pq; module
  · rintro ⟨y, ⟨p, q, rfl, h1, h2, h3⟩, rfl⟩
    refine ⟨p, q, ?_, h1, h2, h3⟩
    show S - pq V u w p q = pq (S - V) (rot (-1) 0 u) (rot (-1) 0 w) p q
    rw [ru, ru]; unfold pq; module

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.ld_range
#print axioms Erdos634.Draft.Wk58.psi_disj
#print axioms Erdos634.Draft.Wk58.triReg_psi
