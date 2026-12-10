import Erdos634.Draft.Wk78B
import Erdos634.Draft.Wk78C

/-!
# Wk106A: in the printed setting of Lemmas 8.1 and 9.1, every graph edge lies on a directed cycle

Laczkovich, DCG 48 (2012), Lemmas 8.1 and 9.1.  Under the hypotheses of `Wk78.lemma91_printed` (resp. `Wk78.lemma81_printed`),
every edge of `Gamma_a` (resp. `Gamma_a ∪ Gamma_k`) lies on a directed cycle with pairwise different vertices.  So "the graph is
non-empty" is equivalent to "the graph has such a cycle".

This is a REDUCTION only.  It neither exhibits a non-empty graph nor proves the graph empty.

All mathematics (the graphs and their balance and degree properties) is Laczkovich's.  Formalization debt only.  NOTE, UNAUDITED.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21
  Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal.Graph (NotComb)

namespace Erdos634.Draft.LaczFormal.Wk106

/-- A finite digraph in which in-neighbours are unique and every head has an out-edge: every edge lies on a directed cycle with
pairwise different vertices. -/
theorem cycle_of_edge {β : Type*} [Finite β] (R : β → β → Prop) (hin : ∀ x x' y, R x y → R x' y → x = x')
    (hout : ∀ x y, R x y → ∃ z, R y z) {x y : β} (hxy : R x y) :
    ∃ (n : ℕ) (v : ℕ → β), 0 < n ∧ v 0 = x ∧ v 1 = y ∧ (∀ k, R (v k) (v (k + 1))) ∧ (∀ k, v (k + n) = v k) ∧
      Set.InjOn v (Set.Iio n) := by
  classical
  let succ : β → β := fun b => if h : ∃ z, R b z then h.choose else b
  have hsucc : ∀ a b, R a b → R b (succ b) := by
    intro a b h
    have hb := hout a b h
    simp only [succ, dif_pos hb]
    exact hb.choose_spec
  let step : {p : β × β // R p.1 p.2} → {p : β × β // R p.1 p.2} :=
    fun p => ⟨(p.1.2, succ p.1.2), hsucc _ _ p.2⟩
  have hstep : Function.Injective step := by
    rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ e
    have e1 : b = b' := congrArg (fun q : {p : β × β // R p.1 p.2} => q.1.1) e
    subst e1
    have e2 : a = a' := hin a a' b h h'
    subst e2
    rfl
  let e0 : {p : β × β // R p.1 p.2} := ⟨(x, y), hxy⟩
  let w : ℕ → {p : β × β // R p.1 p.2} := fun k => step^[k] e0
  let n := Function.minimalPeriod step e0
  have hper : e0 ∈ Function.periodicPts step := hstep.mem_periodicPts e0
  have hn : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hwn : ∀ k, w (k + n) = w k := by
    intro k
    show step^[k + n] e0 = step^[k] e0
    rw [Function.iterate_add_apply]
    exact congrArg _ Function.iterate_minimalPeriod
  have hwsucc : ∀ k, w (k + 1) = step (w k) := fun k => Function.iterate_succ_apply' step k e0
  have hnext : ∀ k, (w (k + 1)).1.1 = (w k).1.2 := by
    intro k; rw [hwsucc]
  have hsnd : ∀ k, (w (k + 1)).1.2 = succ (w (k + 1)).1.1 := by
    intro k; rw [hwsucc]
  have hdet : ∀ k, (w (k + n)).1.2 = succ (w (k + n)).1.1 := by
    intro k
    obtain ⟨m, hm⟩ : ∃ m, k + n = m + 1 := ⟨k + n - 1, by omega⟩
    rw [hm]; exact hsnd m
  refine ⟨n, fun k => (w k).1.1, hn, rfl, ?_, ?_, ?_, ?_⟩
  · exact hnext 0
  · intro k
    show R (w k).1.1 (w (k + 1)).1.1
    rw [hnext]; exact (w k).2
  · intro k
    show (w (k + n)).1.1 = (w k).1.1
    rw [hwn]
  · intro i hi j hj hij
    have h1 : (w (i + n)).1.1 = (w (j + n)).1.1 := by rw [hwn, hwn]; exact hij
    have h2 : (w (i + n)).1.2 = (w (j + n)).1.2 := by rw [hdet, hdet, h1]
    have h3 : w i = w j := by
      rw [← hwn i, ← hwn j]
      exact Subtype.ext (Prod.ext h1 h2)
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h3

/-- The same on a finite set of points of the plane, from the balance clause (i) written as in the printed-form theorems. -/
theorem cycle_of_balance (V : Finset Plane) (R : Plane → Plane → Prop) (E : Finset (↥V × ↥V))
    (hE : ∀ e : ↥V × ↥V, e ∈ E ↔ R e.1.1 e.2.1) (hmem : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    (hin : ∀ x x' y, R x y → R x' y → x = x')
    (hbal : ∀ v : ↥V, (E.filter fun e => e.1 = v).card = (E.filter fun e => e.2 = v).card)
    {X H : Plane} (hXH : R X H) :
    ∃ (n : ℕ) (v : ℕ → Plane), 0 < n ∧ v 0 = X ∧ v 1 = H ∧ (∀ k, R (v k) (v (k + 1))) ∧ (∀ k, v (k + n) = v k) ∧
      Set.InjOn v (Set.Iio n) := by
  classical
  have hout : ∀ x y : ↥V, R x.1 y.1 → ∃ z : ↥V, R y.1 z.1 := by
    intro x y h
    have h1 : 0 < (E.filter fun e => e.2 = y).card :=
      Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨(hE _).mpr h, rfl⟩⟩
    rw [← hbal y] at h1
    obtain ⟨e, he⟩ := Finset.card_pos.mp h1
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    refine ⟨e.2, ?_⟩
    have := (hE e).mp he1
    rw [he2] at this
    exact this
  obtain ⟨n, v, hn, v0, v1, vR, vper, vinj⟩ :=
    cycle_of_edge (fun a b : ↥V => R a.1 b.1) (fun a a' b h h' => Subtype.ext (hin _ _ _ h h')) hout
      (x := ⟨X, (hmem X H hXH).1⟩) (y := ⟨H, (hmem X H hXH).2⟩) hXH
  refine ⟨n, fun k => (v k).1, hn, ?_, ?_, vR, fun k => ?_, fun i hi j hj h => ?_⟩
  · show (v 0).1 = X
    rw [v0]
  · show (v 1).1 = H
    rw [v1]
  · show (v (k + n)).1 = (v k).1
    rw [vper]
  · exact vinj hi hj (Subtype.ext h)

variable {N M : ℕ} [NeZero M]

/-- **Setting of Lemma 9.1**: every edge of `Gamma_a` lies on a directed cycle with pairwise different vertices. -/
theorem lemma91_edge_on_cycle (T : PolyTiling N M) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v)
    (hregc : ∀ X, cntR T.C idx X 0 = cntR T.C idx X 1)
    (hγ : angleAt T.C.model 2 = Real.pi / 2)
    (hnc : NotComb (slen T.C 0) (slen T.C 1) (slen T.C 2))
    {X H : Plane} (hXH : GaEdge T.C.toRegionDissection (slen T.C 0) X H) :
    ∃ (n : ℕ) (v : ℕ → Plane), 0 < n ∧ v 0 = X ∧ v 1 = H ∧
      (∀ k, GaEdge T.C.toRegionDissection (slen T.C 0) (v k) (v (k + 1))) ∧ (∀ k, v (k + n) = v k) ∧
      Set.InjOn v (Set.Iio n) := by
  classical
  haveI : HasFansC T.C.toRegionDissection := hasFansC_poly _ T.P T.region_eq
  have hidx := (idx_dist_of_angle T.C idx hidxA)
  have hin : ∀ x x' y : Plane, GaEdge T.C.toRegionDissection (slen T.C 0) x y →
      GaEdge T.C.toRegionDissection (slen T.C 0) x' y → x = x' := by
    intro x x' y h1 h2
    exact Erdos634.Draft.LaczFormal.RG.ga_indegree T.C idx hidx hnc h1 h2
  have hE : ∀ e : ↥(vtxSet T.C.toRegionDissection) × ↥(vtxSet T.C.toRegionDissection),
      e ∈ GAset T.C ↔ GaEdge T.C.toRegionDissection (slen T.C 0) e.1.1 e.2.1 := by
    intro e
    unfold GAset
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have hmem : ∀ x y : Plane, GaEdge T.C.toRegionDissection (slen T.C 0) x y →
      x ∈ vtxSet T.C.toRegionDissection ∧ y ∈ vtxSet T.C.toRegionDissection := by
    intro x y hxy
    have he := ga_edge_endpoints _ _ hxy
    exact ⟨mem_vtxSet.mpr he.1, mem_vtxSet.mpr he.2⟩
  have h : ∀ v : ↥(vtxSet T.C.toRegionDissection),
      ((GAset T.C).filter fun e => e.1 = v).card = ((GAset T.C).filter fun e => e.2 = v).card :=
    lemma91_i T.C idx hidx hidxA hnc
      (CaseV.hab (D := T.C) (idx := idx) ⟨idx_dist_of_angle T.C idx hidxA, hidxA, hnc, hγ, fun X => hregc X⟩)
      (CaseV.hac (D := T.C) (idx := idx) ⟨idx_dist_of_angle T.C idx hidxA, hidxA, hnc, hγ, fun X => hregc X⟩)
      (CaseV.toG (D := T.C) (idx := idx) ⟨idx_dist_of_angle T.C idx hidxA, hidxA, hnc, hγ, fun X => hregc X⟩).hhp
  exact cycle_of_balance (vtxSet T.C.toRegionDissection)
    (fun x y => GaEdge T.C.toRegionDissection (slen T.C 0) x y) (GAset T.C) hE hmem hin h hXH

/-- **Setting of Lemma 8.1**: every edge of `Gamma_a ∪ Gamma_k` lies on a directed cycle with pairwise different vertices. -/
theorem lemma81_edge_on_cycle (T : PolyTiling N M) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v)
    (hregc : ∀ X, cntR T.C idx X 0 = cntR T.C idx X 1)
    (hγ : angleAt T.C.model 2 = Real.pi / 3)
    (hnc : NotComb (slen T.C 0) (slen T.C 1) (slen T.C 2))
    {X H : Plane} (hXH : GE T.C idx X H) :
    ∃ (n : ℕ) (v : ℕ → Plane), 0 < n ∧ v 0 = X ∧ v 1 = H ∧
      (∀ k, GE T.C idx (v k) (v (k + 1))) ∧ (∀ k, v (k + n) = v k) ∧ Set.InjOn v (Set.Iio n) := by
  classical
  haveI : HasFansC T.C.toRegionDissection := hasFansC_poly _ T.P T.region_eq
  have hc : CaseIV T.C idx := ⟨idx_dist_of_angle T.C idx hidxA, hidxA, hnc, hγ, fun X => hregc X⟩
  have hin : ∀ x x' y : Plane, GE T.C idx x y → GE T.C idx x' y → x = x' := by
    intro x x' y h1 h2
    exact Erdos634.Draft.LaczFormal.RG.GE_indegree T.C idx hc.hidx hc.hidxA hc.hnc hc.harith hc.hregc
      (Erdos634.Draft.LaczFormal.RG.beta_le_three' T.C idx hc) h1 h2
  have hE : ∀ e : ↥(vtxSet T.C.toRegionDissection) × ↥(vtxSet T.C.toRegionDissection),
      e ∈ GEset T.C idx ↔ GE T.C idx e.1.1 e.2.1 := by
    intro e
    unfold GEset
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have hmem : ∀ x y : Plane, GE T.C idx x y →
      x ∈ vtxSet T.C.toRegionDissection ∧ y ∈ vtxSet T.C.toRegionDissection := by
    intro x y hxy
    have he := GE_endpoints' T.C idx hxy
    exact ⟨mem_vtxSet.mpr he.1, mem_vtxSet.mpr he.2⟩
  have h : ∀ v : ↥(vtxSet T.C.toRegionDissection),
      ((GEset T.C idx).filter fun e => e.1 = v).card = ((GEset T.C idx).filter fun e => e.2 = v).card :=
    lemma81_i' T.C T.P T.region_eq idx hc
  exact cycle_of_balance (vtxSet T.C.toRegionDissection)
    (fun x y => GE T.C idx x y) (GEset T.C idx) hE hmem hin h hXH

/-- **Control for the generic lemma** (its hypotheses are satisfiable): the 3-cycle on `Fin 3`. -/
theorem cycle_of_edge_witness :
    ∃ (n : ℕ) (v : ℕ → Fin 3), 0 < n ∧ v 0 = 0 ∧ v 1 = 1 ∧ (∀ k, v (k + 1) = v k + 1) ∧ (∀ k, v (k + n) = v k) ∧
      Set.InjOn v (Set.Iio n) :=
  cycle_of_edge (fun a b : Fin 3 => b = a + 1) (fun x x' y h h' => add_right_cancel (h.symm.trans h'))
    (fun _ y _ => ⟨y + 1, rfl⟩) (by decide)

end Erdos634.Draft.LaczFormal.Wk106

#print axioms Erdos634.Draft.LaczFormal.Wk106.cycle_of_edge
#print axioms Erdos634.Draft.LaczFormal.Wk106.lemma91_edge_on_cycle
#print axioms Erdos634.Draft.LaczFormal.Wk106.lemma81_edge_on_cycle
#print axioms Erdos634.Draft.LaczFormal.Wk106.cycle_of_edge_witness
