import Erdos634.Draft.Wk51P
import Erdos634.Draft.Wk53A

/-!
# Wk53E: the region identity of a polygon surgery, for three polygons with winding numbers in `{0,1}` (generic form, no clearance)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemmas 7, 8, Theorem 3 (the deleted piece).
`Wk51P.transfer` was written for the strip of Lemma 7 and used the clearance `Tin_notin_E` (the deleted trapezoids lie inside `A`).  Here the clearance is not needed:
* `Reg_union_gen`: if `f, g, h` are closed polygons with `W01` (winding numbers in `{0,1}` off their edges) and `windP f = windP g + windP h` off the three edge sets, then
  `Reg f = Reg g ∪ Reg h` (`Reg = closure {off the edges, winding != 0}`).
* `Reg_disjoint_gen`: and the interiors of `Reg g` and `Reg h` are disjoint.
* `transfer_gen`: `TrapDec (Reg g) k`, `TrapDec (Reg h) m` give `TrapDec (Reg f) (k + m)`.
The deleted piece lies in `A` because the winding identity, `W01 A` and `W01 A'` already force `windP A = 1` on it.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.Wk51 Erdos634.Draft.Wk48 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k]

/-- the three edge sets -/
def Gen (f : Fin n → Plane) (g : Fin m → Plane) (h : Fin k → Plane) : Set Plane := edgeSetP f ∪ edgeSetP g ∪ edgeSetP h

theorem interior_Gen (f : Fin n → Plane) (g : Fin m → Plane) (h : Fin k → Plane) : interior (Gen f g h) = ∅ := by
  unfold Gen
  have h1 : IsClosed (edgeSetP f ∪ edgeSetP g) := ((isCompact_edgeSetP _).isClosed).union (isCompact_edgeSetP _).isClosed
  have h2 : interior (edgeSetP f ∪ edgeSetP g) = ∅ :=
    interior_union_closed (isCompact_edgeSetP _).isClosed (interior_edgeSetP _) (interior_edgeSetP _)
  exact interior_union_closed h1 h2 (interior_edgeSetP _)

theorem notin_Gen {f : Fin n → Plane} {g : Fin m → Plane} {h : Fin k → Plane} {z : Plane} (hz : z ∉ Gen f g h) :
    z ∉ edgeSetP f ∧ z ∉ edgeSetP g ∧ z ∉ edgeSetP h :=
  ⟨fun h' => hz (Or.inl (Or.inl h')), fun h' => hz (Or.inl (Or.inr h')), fun h' => hz (Or.inr h')⟩

theorem Reg_union_gen (f : Fin n → Plane) (g : Fin m → Plane) (h : Fin k → Plane) (hf : W01 f) (hg : W01 g) (hh : W01 h)
    (hsum : ∀ z, z ∉ edgeSetP f → z ∉ edgeSetP g → z ∉ edgeSetP h → windP f z = windP g z + windP h z) :
    Reg f = Reg g ∪ Reg h := by
  have hG := interior_Gen f g h
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro z hz
    have hzc : z ∈ closure ({z | z ∉ edgeSetP f ∧ windP f z ≠ 0} \ Gen f g h) :=
      region_sub_closure_generic (isOpen_wregion f) hG hz
    refine closure_minimal ?_ (isClosed_closure.union isClosed_closure) hzc
    rintro w ⟨⟨hwf, hw1⟩, hwG⟩
    obtain ⟨a1, a2, a3⟩ := notin_Gen hwG
    have hs := hsum w a1 a2 a3
    by_cases hg0 : windP g w = 0
    · right
      apply subset_closure
      refine ⟨a3, fun h0 => hw1 ?_⟩
      rw [hs, hg0, h0]; norm_num
    · left
      exact subset_closure ⟨a2, hg0⟩
  · apply Set.union_subset
    · apply closure_minimal _ isClosed_closure
      intro z hz
      have hzc : z ∈ closure ({z | z ∉ edgeSetP g ∧ windP g z ≠ 0} \ Gen f g h) :=
        region_sub_closure_generic (isOpen_wregion g) hG hz
      refine closure_mono ?_ hzc
      rintro w ⟨⟨hwg, hw1⟩, hwG⟩
      obtain ⟨a1, a2, a3⟩ := notin_Gen hwG
      have hs := hsum w a1 a2 a3
      have h1 : windP g w = 1 := by
        rcases hg w hwg with h' | h'
        · exact absurd h' hw1
        · exact h'
      have h2 : 0 ≤ windP h w := by rcases hh w a3 with h' | h' <;> rw [h'] <;> norm_num
      refine ⟨a1, ?_⟩
      rw [hs, h1]; intro h0; linarith
    · apply closure_minimal _ isClosed_closure
      intro z hz
      have hzc : z ∈ closure ({z | z ∉ edgeSetP h ∧ windP h z ≠ 0} \ Gen f g h) :=
        region_sub_closure_generic (isOpen_wregion h) hG hz
      refine closure_mono ?_ hzc
      rintro w ⟨⟨hwh, hw1⟩, hwG⟩
      obtain ⟨a1, a2, a3⟩ := notin_Gen hwG
      have hs := hsum w a1 a2 a3
      have h1 : windP h w = 1 := by
        rcases hh w hwh with h' | h'
        · exact absurd h' hw1
        · exact h'
      have h2 : 0 ≤ windP g w := by rcases hg w a2 with h' | h' <;> rw [h'] <;> norm_num
      refine ⟨a1, ?_⟩
      rw [hs, h1]; intro h0; linarith

theorem Reg_disjoint_gen (f : Fin n → Plane) (g : Fin m → Plane) (h : Fin k → Plane) (hf : W01 f) (hg : W01 g) (hh : W01 h)
    (hsum : ∀ z, z ∉ edgeSetP f → z ∉ edgeSetP g → z ∉ edgeSetP h → windP f z = windP g z + windP h z) :
    Disjoint (interior (Reg g)) (interior (Reg h)) := by
  have hG := interior_Gen f g h
  rw [Set.disjoint_left]
  intro w0 h1 h2
  set U : Set Plane := interior (Reg g) ∩ interior (Reg h) with hU
  have hUo : IsOpen U := isOpen_interior.inter isOpen_interior
  have hw0 : w0 ∈ U := ⟨h1, h2⟩
  have hcl : w0 ∈ closure {z | z ∉ edgeSetP g ∧ windP g z ≠ 0} := interior_subset h1
  obtain ⟨w1, hw1U, hw1Ω⟩ := mem_closure_iff.mp hcl U hUo hw0
  set V : Set Plane := U ∩ {z | z ∉ edgeSetP g ∧ windP g z ≠ 0} with hV
  have hVo : IsOpen V := hUo.inter (isOpen_wregion _)
  have hVne : V.Nonempty := ⟨w1, hw1U, hw1Ω⟩
  have hVG : ¬ V ⊆ Gen f g h := by
    intro hsub
    have : V ⊆ interior (Gen f g h) := interior_maximal hsub hVo
    rw [hG] at this
    exact (Set.eq_empty_iff_forall_notMem.mp (Set.subset_empty_iff.mp this)) _ hVne.choose_spec
  obtain ⟨w, hwV, hwG⟩ := Set.not_subset.mp hVG
  obtain ⟨⟨_, hwh⟩, hwg, hwg0⟩ := hwV
  obtain ⟨a1, a2, a3⟩ := notin_Gen hwG
  have hs := hsum w a1 a2 a3
  have hwReg : w ∈ Reg h := interior_subset hwh
  have hh1 : windP h w ≠ 0 := wind_ne_of_closure h w a3 hwReg
  have hg1 : windP g w = 1 := by
    rcases hg w a2 with h' | h'
    · exact absurd h' hwg0
    · exact h'
  have hh2 : windP h w = 1 := by
    rcases hh w a3 with h' | h'
    · exact absurd h' hh1
    · exact h'
  rcases hf w a1 with h' | h' <;> linarith

theorem transfer_gen (γ δ : ℝ) (f : Fin n → Plane) (g : Fin m → Plane) (h : Fin k → Plane) (hf : W01 f) (hg : W01 g) (hh : W01 h)
    (hsum : ∀ z, z ∉ edgeSetP f → z ∉ edgeSetP g → z ∉ edgeSetP h → windP f z = windP g z + windP h z) {k1 k2 : ℕ}
    (h1 : TrapDec γ δ (Reg g) k1) (h2 : TrapDec γ δ (Reg h) k2) : TrapDec γ δ (Reg f) (k1 + k2) := by
  rw [Reg_union_gen f g h hf hg hh hsum]
  exact TrapDec.union' h1 h2 (Reg_disjoint_gen f g h hf hg hh hsum)

end

end Erdos634.Draft.Wk53
