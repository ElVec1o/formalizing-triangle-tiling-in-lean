import Erdos634.Draft.LaczPathParityC4

/-!
# Path parity, Lemma 4, chunk C5: the algebraic reduction (NOTE, UNAUDITED).  Credit: Beeson, Laczkovich.

No geometry.  If every closed dual walk has, edge by edge mod 2, the same multiplicities as a sum of fan walks (walks all of whose
lengths are even), then every closed dual walk is even: `|w| = sum over edges of multiplicity`.  The geometric content of the
printed homotopy step is thereby isolated in the single hypothesis `GeneratedByFans` (still to be proved).
-/

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczPathParityB

open scoped Classical

/-- the cyclic edge list of a closed walk (as unordered pairs). -/
def edgeList {N : ℕ} (w : List (Fin N)) : List (Sym2 (Fin N)) :=
  (w.zip (w.rotate 1)).map (fun p => s(p.1, p.2))

theorem edgeList_length {N : ℕ} (w : List (Fin N)) : (edgeList w).length = w.length := by
  simp [edgeList]

theorem sum_count_edgeList {N : ℕ} (w : List (Fin N)) :
    ∑ e : Sym2 (Fin N), (edgeList w).count e = w.length := by
  rw [← edgeList_length]
  have := Multiset.sum_count_eq_card (s := (Finset.univ : Finset (Sym2 (Fin N)))) (m := ((edgeList w : List _) : Multiset _))
    (fun a _ => Finset.mem_univ a)
  simpa using this

/-- **the single geometric hypothesis**: closed dual walks are mod-2 sums of walks from the family `F` (fan cycles). -/
def GeneratedByFans {N : ℕ} (D : Dissection N) (F : List (Fin N) → Prop) : Prop :=
  ∀ w, ClosedDualWalk D w → ∃ fs : List (List (Fin N)), (∀ f ∈ fs, F f) ∧
    ∀ e : Sym2 (Fin N), (((edgeList w).count e : ℕ) : ZMod 2) = (fs.map (fun f => (((edgeList f).count e : ℕ) : ZMod 2))).sum

theorem sum_list_comm {α ι : Type*} [Fintype ι] (fs : List α) (g : α → ι → ZMod 2) :
    ∑ e, (fs.map (fun f => g f e)).sum = (fs.map (fun f => ∑ e, g f e)).sum := by
  induction fs with
  | nil => simp
  | cons a t ih => simp [Finset.sum_add_distrib, ih]

theorem even_of_generated {N : ℕ} (D : Dissection N) (F : List (Fin N) → Prop) (hF : ∀ f, F f → Even f.length)
    (hgen : GeneratedByFans D F) : ∀ w, ClosedDualWalk D w → Even w.length := by
  intro w hw
  obtain ⟨fs, hfs, hc⟩ := hgen w hw
  have key : ((w.length : ℕ) : ZMod 2) = 0 := by
    rw [← sum_count_edgeList w]
    push_cast
    simp_rw [hc]
    rw [sum_list_comm fs (fun f e => (((edgeList f).count e : ℕ) : ZMod 2))]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    rw [← Nat.cast_sum, sum_count_edgeList]
    exact (ZMod.natCast_eq_zero_iff_even).2 (hF f (hfs f hf))
  exact (ZMod.natCast_eq_zero_iff_even).1 key

/-- P1 follows from the geometric hypothesis `GeneratedByFans` for the family of fan cycles at interior vertices. -/
theorem vertexCyclesGenerate_of_generated {N : ℕ} (D : Dissection N)
    (hgen : GeneratedByFans D (fun f => ∃ V, V ∈ interior D.target.carrier ∧ (∃ i k, (D.tile i).pts k = V) ∧
      f.length = Fintype.card (AtV D V))) (hF : InteriorFansEven D) : ∀ w, ClosedDualWalk D w → Even w.length :=
  even_of_generated D _ (fun f ⟨V, hV, hv, hl⟩ => hl ▸ hF V hV hv) hgen

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.vertexCyclesGenerate_of_generated
