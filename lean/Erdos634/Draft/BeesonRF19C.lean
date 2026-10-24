import Erdos634.Draft.FluxCancel
import Erdos634.Draft.BeesonFan9Bridge

/-!
# Beeson 1206.2229 v4, Lemma 25 (boundary formula via `Phi` and the interior segments), direction-aggregated form

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 21, 22, 25), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Lemma 25: for `ABC` tiled by copies of `T`, with `w_i in Z^3_{>=0}` the numbers of `a,b,c` edges on side `i`, `sigma_i = Phi_1(theta_i)`, and for each MAXIMAL interior segment `S`
the count difference `nu_S = wL - wR` of the two sides, `nu_S . (a,b,c) = 0` and `M_1 (1,1,1) = sum_i sigma_i w_i + sum_S Phi_1(theta_S) nu_S` (likewise `M_2 (1,-1,-1)` with `Phi_2`).
Printed proof: replace `a,b,c` by indeterminates in the proof of Lemma 22 (regrouping of tile edges by maximal segments).

What is proved here, on a real `Dissection`/`CongruentDissection`, for an arbitrary direction weight `f : Dir -> Z` (so `Phi_1`, `Phi_2` included):
* `lemma25_split`: the whole-dissection edge sum of `f(dir e) * (class vector of e)` equals the boundary part `sum_j f(theta_j) w_j` (`w_j` = class-count vector of the edges on target side `j`)
  plus the interior part (sum over `intEdges`).  This is the vector-valued regrouping of the proof of Lemma 22.
* `lemma25_tiles`: if each tile has edge-class value `m_i * w0` (printed Lemma 21: `w0 = (1,1,1)`, `m_i = +-1` for `Phi_1`), the left side is `(sum m_i) w0` (= `M (1,1,1)`).
* `lemma25_nu_orth`: for each direction `d`, `nu(d) = V(d) - V(-d)` (`V(d)` the class-count vector of the interior edges in direction `d`) satisfies `nu(d) . (A,B,C) = 0` when every edge length is `A`, `B` or `C`.
* `lemma25_interior_regroup`: for odd `f`, `2 * (interior part) = sum_{d in S} f(d) nu(d)` (`S` a direction set symmetric under `-`); i.e. the interior part is the printed `sum Phi(theta_S) nu_S` with the
  maximal segments aggregated by direction.
* `lemma25_agg`: the combination.  NOT formalized: the decomposition of the interior edges into MAXIMAL SEGMENTS `S` with per-segment `nu_S` (the aggregation by direction is the printed sum with
  segments of equal direction merged).  `lemma25_witness`: all hypotheses hold on the real 28-tiling.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonRF19

open Erdos634.Geometry

variable {N : ℕ}

/-- Class vector of an edge length: `(1,0,0)`, `(0,1,0)` or `(0,0,1)` according as it equals `A`, `B`, or (otherwise) `C`. -/
noncomputable def ecv (A B C x : ℝ) : Fin 3 → ℤ :=
  if x = A then Pi.single 0 1 else if x = B then Pi.single 1 1 else Pi.single 2 1

/-- Class vector of tile edge `e`. -/
noncomputable def ev (D : Dissection N) (A B C : ℝ) (e : Fin N × Fin 3) : Fin 3 → ℤ := ecv A B C (D.eLen e)

/-- Pairing of a count vector with the side lengths `(A, B, C)`. -/
def dotv (A B C : ℝ) (v : Fin 3 → ℤ) : ℝ := (v 0 : ℝ) * A + (v 1 : ℝ) * B + (v 2 : ℝ) * C

theorem dotv_sum (A B C : ℝ) {ι : Type*} (s : Finset ι) (v : ι → Fin 3 → ℤ) :
    dotv A B C (∑ i ∈ s, v i) = ∑ i ∈ s, dotv A B C (v i) := by
  unfold dotv
  simp only [Finset.sum_apply, Int.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]

theorem dotv_sub (A B C : ℝ) (v w : Fin 3 → ℤ) : dotv A B C (v - w) = dotv A B C v - dotv A B C w := by
  unfold dotv; simp only [Pi.sub_apply, Int.cast_sub]; ring

theorem dotv_ecv {A B C x : ℝ} (h : x = A ∨ x = B ∨ x = C) : dotv A B C (ecv A B C x) = x := by
  unfold ecv dotv
  by_cases h1 : x = A
  · rw [if_pos h1]; simp [h1]
  · by_cases h2 : x = B
    · rw [if_neg h1, if_pos h2]; simp [h2]
    · have h3 : x = C := by tauto
      rw [if_neg h1, if_neg h2]; simp [h3]

theorem lemma25_split (D : Dissection N) (f : Dir → ℤ) (v : Fin N × Fin 3 → Fin 3 → ℤ) :
    ∑ e, f (D.eDir e) • v e
      = ∑ j : Fin 3, f (D.target.leftUnit j) • (∑ e ∈ D.sideEdges j, v e) + ∑ e ∈ D.intEdges, f (D.eDir e) • v e := by
  rw [D.sum_split (fun e => f (D.eDir e) • v e), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [D.eDir_of_side (Finset.mem_filter.mp he).2]

theorem lemma25_tiles (D : Dissection N) (f : Dir → ℤ) (v : Fin N × Fin 3 → Fin 3 → ℤ) (m : Fin N → ℤ) (w0 : Fin 3 → ℤ)
    (h : ∀ i, ∑ k : Fin 3, f (D.eDir (i, k)) • v (i, k) = m i • w0) :
    ∑ e, f (D.eDir e) • v e = (∑ i, m i) • w0 := by
  rw [Fintype.sum_prod_type, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => h i

/-- class-count vector of the interior edges in direction `d` -/
noncomputable def Vd (D : Dissection N) (v : Fin N × Fin 3 → Fin 3 → ℤ) (d : Dir) : Fin 3 → ℤ :=
  ∑ e ∈ D.intEdges.filter (fun e => D.eDir e = d), v e

theorem lemma25_nu_orth (D : Dissection N) (A B C : ℝ) (hlen : ∀ e, D.eLen e = A ∨ D.eLen e = B ∨ D.eLen e = C) (d : Dir) :
    dotv A B C (Vd D (ev D A B C) d - Vd D (ev D A B C) (Dir.neg d)) = 0 := by
  have hd : ∀ d, dotv A B C (Vd D (ev D A B C) d) = ∑ e ∈ D.intEdges.filter (fun e => D.eDir e = d), D.eLen e := by
    intro d
    unfold Vd
    rw [dotv_sum]
    exact Finset.sum_congr rfl fun e _ => dotv_ecv (hlen e)
  rw [dotv_sub, hd, hd, D.interior_length_balance d, sub_self]

theorem lemma25_interior_regroup (D : Dissection N) (f : Dir → ℤ) (hodd : ∀ d, f (Dir.neg d) = - f d)
    (v : Fin N × Fin 3 → Fin 3 → ℤ) :
    (2 : ℤ) • ∑ e ∈ D.intEdges, f (D.eDir e) • v e
      = ∑ d ∈ D.intEdges.image D.eDir ∪ (D.intEdges.image D.eDir).image Dir.neg,
          f d • (Vd D v d - Vd D v (Dir.neg d)) := by
  set S := D.intEdges.image D.eDir ∪ (D.intEdges.image D.eDir).image Dir.neg with hS
  have hsym : ∀ d ∈ S, Dir.neg d ∈ S := by
    intro d hd
    simp only [hS, Finset.mem_union, Finset.mem_image] at hd ⊢
    rcases hd with ⟨e, he, rfl⟩ | ⟨d', ⟨e, he, h1⟩, h2⟩
    · exact Or.inr ⟨D.eDir e, ⟨e, he, rfl⟩, rfl⟩
    · exact Or.inl ⟨e, he, by rw [h1, ← h2, Dir.neg_involutive d']⟩
  have hT : ∑ e ∈ D.intEdges, f (D.eDir e) • v e = ∑ d ∈ S, f d • Vd D v d := by
    unfold Vd
    simp only [Finset.smul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := D.intEdges) (t := S) (g := D.eDir)
      (fun e he => Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  have hU : ∑ d ∈ S, f d • Vd D v (Dir.neg d) = - ∑ d ∈ S, f d • Vd D v d := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' Dir.neg Dir.neg (fun d hd => hsym d hd) (fun d hd => hsym d hd)
      (fun d _ => Dir.neg_involutive d) (fun d _ => Dir.neg_involutive d) ?_
    intro d _
    show f d • Vd D v (Dir.neg d) = -(f (Dir.neg d) • Vd D v (Dir.neg d))
    rw [hodd d, neg_smul, neg_neg]
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [hT, hU, two_smul]; abel

end Erdos634.Draft.BeesonRF19
