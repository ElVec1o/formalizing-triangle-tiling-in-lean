import Erdos634.Draft.Wk53E

/-!
# Wk64A: the region identity of a polygon that is a union of `k` polygons (k-fold form of `Wk53.Reg_union_gen`)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II (the spiral polygon `D` is the union of the `k` trapezoids).
`Reg_union_fam`: `f` a closed polygon, `g i` (`i` in a finite set `s`) closed polygons, all with winding numbers in `{0,1}` off their edges, and `windP f = sum_{i in s} windP (g i)` off all the edges:
`Reg f = union_{i in s} Reg (g i)` and the interiors of the `Reg (g i)`, `i in s`, are pairwise disjoint (`Reg_disjoint_fam`).  `transfer_fam`: the corresponding `TrapDec` transfer.
-/

namespace Erdos634.Draft.Wk64

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.Wk51 Erdos634.Draft.Wk48 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk53

section
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- the edge sets of `f` and of the family -/
def GenF (f : Fin n → Plane) (s : Finset ℕ) (g : ℕ → Fin m → Plane) : Set Plane :=
  edgeSetP f ∪ ⋃ i ∈ s, edgeSetP (g i)

theorem interior_GenF (f : Fin n → Plane) (s : Finset ℕ) (g : ℕ → Fin m → Plane) : interior (GenF f s g) = ∅ := by
  unfold GenF
  exact interior_union_closed (isCompact_edgeSetP _).isClosed (interior_edgeSetP _)
    (interior_iUnion_fin s (fun i => edgeSetP (g i)) (fun i => (isCompact_edgeSetP _).isClosed) (fun i => interior_edgeSetP _))

theorem notin_GenF {f : Fin n → Plane} {s : Finset ℕ} {g : ℕ → Fin m → Plane} {z : Plane} (hz : z ∉ GenF f s g) :
    z ∉ edgeSetP f ∧ ∀ i ∈ s, z ∉ edgeSetP (g i) := by
  refine ⟨fun h' => hz (Or.inl h'), fun i hi h' => hz (Or.inr ?_)⟩
  exact Set.mem_biUnion hi h'

theorem Reg_union_fam (f : Fin n → Plane) (s : Finset ℕ) (g : ℕ → Fin m → Plane) (hf : W01 f) (hg : ∀ i ∈ s, W01 (g i))
    (hsum : ∀ z, z ∉ edgeSetP f → (∀ i ∈ s, z ∉ edgeSetP (g i)) → windP f z = ∑ i ∈ s, windP (g i) z) :
    Reg f = ⋃ i ∈ s, Reg (g i) := by
  have hG := interior_GenF f s g
  have hcl : IsClosed (⋃ i ∈ s, Reg (g i)) := isClosed_biUnion_finset (fun i _ => isClosed_closure)
  apply Set.Subset.antisymm
  · apply closure_minimal _ hcl
    intro z hz
    have hzc : z ∈ closure ({z | z ∉ edgeSetP f ∧ windP f z ≠ 0} \ GenF f s g) :=
      region_sub_closure_generic (isOpen_wregion f) hG hz
    refine closure_minimal ?_ hcl hzc
    rintro w ⟨⟨hwf, hw1⟩, hwG⟩
    obtain ⟨a1, a2⟩ := notin_GenF hwG
    have hs := hsum w a1 a2
    have hne : ∑ i ∈ s, windP (g i) w ≠ 0 := by rw [← hs]; exact hw1
    obtain ⟨i, hi, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact Set.mem_biUnion hi (subset_closure ⟨a2 i hi, hi0⟩)
  · refine Set.iUnion₂_subset (fun i hi => ?_)
    apply closure_minimal _ isClosed_closure
    intro z hz
    have hzc : z ∈ closure ({z | z ∉ edgeSetP (g i) ∧ windP (g i) z ≠ 0} \ GenF f s g) :=
      region_sub_closure_generic (isOpen_wregion (g i)) hG hz
    refine closure_mono ?_ hzc
    rintro w ⟨⟨hwg, hw1⟩, hwG⟩
    obtain ⟨a1, a2⟩ := notin_GenF hwG
    have hs := hsum w a1 a2
    have h1 : windP (g i) w = 1 := by
      rcases hg i hi w hwg with h' | h'
      · exact absurd h' hw1
      · exact h'
    have h2 : windP (g i) w ≤ ∑ j ∈ s, windP (g j) w :=
      Finset.single_le_sum (f := fun j => windP (g j) w) (fun j hj => by beta_reduce; rcases hg j hj w (a2 j hj) with h' | h' <;> rw [h'] <;> norm_num) hi
    refine ⟨a1, ?_⟩
    rw [hs]; intro h0; linarith

theorem Reg_disjoint_fam (f : Fin n → Plane) (s : Finset ℕ) (g : ℕ → Fin m → Plane) (hf : W01 f) (hg : ∀ i ∈ s, W01 (g i))
    (hsum : ∀ z, z ∉ edgeSetP f → (∀ i ∈ s, z ∉ edgeSetP (g i)) → windP f z = ∑ i ∈ s, windP (g i) z)
    {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    Disjoint (interior (Reg (g i))) (interior (Reg (g j))) := by
  have hG := interior_GenF f s g
  rw [Set.disjoint_left]
  intro w0 h1 h2
  set U : Set Plane := interior (Reg (g i)) ∩ interior (Reg (g j)) with hU
  have hUo : IsOpen U := isOpen_interior.inter isOpen_interior
  have hw0 : w0 ∈ U := ⟨h1, h2⟩
  have hcl : w0 ∈ closure {z | z ∉ edgeSetP (g i) ∧ windP (g i) z ≠ 0} := interior_subset h1
  obtain ⟨w1, hw1U, hw1Ω⟩ := mem_closure_iff.mp hcl U hUo hw0
  set V : Set Plane := U ∩ {z | z ∉ edgeSetP (g i) ∧ windP (g i) z ≠ 0} with hV
  have hVo : IsOpen V := hUo.inter (isOpen_wregion _)
  have hVne : V.Nonempty := ⟨w1, hw1U, hw1Ω⟩
  have hVG : ¬ V ⊆ GenF f s g := by
    intro hsub
    have : V ⊆ interior (GenF f s g) := interior_maximal hsub hVo
    rw [hG] at this
    exact (Set.eq_empty_iff_forall_notMem.mp (Set.subset_empty_iff.mp this)) _ hVne.choose_spec
  obtain ⟨w, hwV, hwG⟩ := Set.not_subset.mp hVG
  obtain ⟨⟨_, hwh⟩, hwg, hwg0⟩ := hwV
  obtain ⟨a1, a2⟩ := notin_GenF hwG
  have hs := hsum w a1 a2
  have hwReg : w ∈ Reg (g j) := interior_subset hwh
  have hh1 : windP (g j) w ≠ 0 := wind_ne_of_closure (g j) w (a2 j hj) hwReg
  have hg1 : windP (g i) w = 1 := by
    rcases hg i hi w hwg with h' | h'
    · exact absurd h' hwg0
    · exact h'
  have hh2 : windP (g j) w = 1 := by
    rcases hg j hj w (a2 j hj) with h' | h'
    · exact absurd h' hh1
    · exact h'
  have hpair : windP (g i) w + windP (g j) w ≤ ∑ t ∈ s, windP (g t) w := by
    have hsub : ({i, j} : Finset ℕ) ⊆ s := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi
      · rw [Finset.mem_singleton.mp hx]; exact hj
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => windP (g t) w) hsub
      (fun t ht _ => by beta_reduce; rcases hg t ht w (a2 t ht) with h' | h' <;> rw [h'] <;> norm_num)
    rw [Finset.sum_pair hij] at this
    exact this
  rcases hf w a1 with h' | h' <;> linarith

theorem transfer_fam (γ δ : ℝ) (f : Fin n → Plane) (s : Finset ℕ) (g : ℕ → Fin m → Plane) (hf : W01 f) (hg : ∀ i ∈ s, W01 (g i))
    (hsum : ∀ z, z ∉ edgeSetP f → (∀ i ∈ s, z ∉ edgeSetP (g i)) → windP f z = ∑ i ∈ s, windP (g i) z)
    (T : ℕ → Set Plane) (hT : ∀ i ∈ s, Reg (g i) = T i) (hsym : ∀ i ∈ s, Erdos634.Draft.Wk38.IsSymTrap γ δ (T i)) :
    TrapDec γ δ (Reg f) s.card := by
  rw [Reg_union_fam f s g hf hg hsum]
  refine ⟨s.image T, Finset.card_image_le, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
    exact hsym i hi
  · ext z
    simp only [Set.mem_sUnion, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨S, ⟨i, hi, rfl⟩, hz⟩
      exact ⟨i, hi, by rw [hT i hi]; exact hz⟩
    · rintro ⟨i, hi, hz⟩
      exact ⟨T i, ⟨i, hi, rfl⟩, by rw [← hT i hi]; exact hz⟩
  · intro S hS S' hS' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hS'
    have hij : i ≠ j := fun e => hne (by rw [e])
    rw [← hT i hi, ← hT j hj]
    exact Reg_disjoint_fam f s g hf hg hsum hi hj hij

end

end Erdos634.Draft.Wk64
