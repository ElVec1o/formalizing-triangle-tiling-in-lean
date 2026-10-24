import Erdos634.Draft.BeesonRF21B
import Erdos634.Draft.BeesonL83A

/-!
# Beeson-Zhang (arXiv 2604.01314v1) Lemma 3.4, degree step: the hypothesis `hbd` (no link ends at a boundary vertex) is a theorem for the digraph of c-links

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, proof of Lemma 3.4), Michael Beeson (1206.1974 v7 Def. 6.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Clause (iii) of a link `XY` of `Gamma_c` (`BeesonL71.LinkC`, `BeesonL83.LinkCPrint`) is a tile edge on the line `XY` that starts at `Y` and extends beyond `Y`.  The open segment `(X,Y)` lies in the interior of the (convex)
target and the tile edge lies in the target, so `Y` is strictly between an interior point and a point of the target and is therefore an interior point: `head_not_frontier`.  Hence no link of the
digraph `CLink D c` (vertices: the tile vertices, links: the pairs `(X,Y)` with `LinkC D c X Y`) ends at a vertex of the boundary of the target: `hbd_cLinks`, which is exactly the hypothesis `hbd` of
`BeesonRF21.no_link_from_boundary`.  `cLinks_no_emanating`: the degree step of Lemma 3.4 with `hbd` discharged; `hout` (out-degree >= 1 at heads, printed Lemma 3.1) and `hin` (in-degree <= 1)
remain hypotheses (named blockers: the vertex-fan layer B1 and Lemma 3.1 on maximal segments).
-/

open Set
open scoped Classical

namespace Erdos634.Draft.BeesonRF23

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83

variable {N : ℕ}

/-- **Core.**  An internal segment `XY` followed by a tile edge `Y -> Y + t (Y - X)` cannot end on the frontier of the target. -/
theorem head_not_frontier (D : Dissection N) {X Y : Plane} (hI : InternalSeg D X Y) {i : Fin N} {m : Fin 3} {t : ℝ}
    (ht : 0 < t)
    (hZ : (((D.tile i).pts (m + 1) = Y ∧ (D.tile i).pts (m + 2) = Y + t • (Y - X)) ∨
      ((D.tile i).pts (m + 2) = Y ∧ (D.tile i).pts (m + 1) = Y + t • (Y - X)))) :
    Y ∉ frontier D.target.carrier := by
  have hZK : Y + t • (Y - X) ∈ D.target.carrier := by
    refine tile_subset_target D i ?_
    rcases hZ with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← h]; exact subset_convexHull ℝ _ ⟨m + 2, rfl⟩
    · rw [← h]; exact subset_convexHull ℝ _ ⟨m + 1, rfl⟩
  have hP : Y - (1 / 2 : ℝ) • (Y - X) ∈ interior D.target.carrier := by
    apply hI.2.2.2.2
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have hseg := D.target.convex.openSegment_interior_closure_subset_interior hP (subset_closure hZK)
  have hY : Y ∈ openSegment ℝ (Y - (1 / 2 : ℝ) • (Y - X)) (Y + t • (Y - X)) := by
    refine ⟨2 * t / (2 * t + 1), 1 / (2 * t + 1), by positivity, by positivity, ?_, ?_⟩
    · field_simp
    · have hb : (1 / (2 * t + 1)) * t = (2 * t / (2 * t + 1)) / 2 := by field_simp
      have h1 : (2 * t / (2 * t + 1)) + 1 / (2 * t + 1) = 1 := by field_simp
      calc (2 * t / (2 * t + 1)) • (Y - (1 / 2 : ℝ) • (Y - X)) + (1 / (2 * t + 1)) • (Y + t • (Y - X))
          = ((2 * t / (2 * t + 1)) + 1 / (2 * t + 1)) • Y +
            ((1 / (2 * t + 1)) * t - (2 * t / (2 * t + 1)) / 2) • (Y - X) := by module
        _ = Y := by rw [h1, hb, sub_self, zero_smul, add_zero, one_smul]
  exact fun hf => hf.2 (hseg hY)

theorem linkC_head_not_frontier (D : Dissection N) (c : ℝ) {X Y : Plane} (hL : LinkC D c X Y) :
    Y ∉ frontier D.target.carrier := by
  obtain ⟨hI, -, σ, -, -, -, -, -, ⟨i, m, -, -, h3⟩, -⟩ := hL
  rcases h3 with ⟨h1, t, ht, h2⟩ | ⟨h1, t, ht, h2⟩
  · exact head_not_frontier D hI ht (Or.inl ⟨h1, h2⟩)
  · exact head_not_frontier D hI ht (Or.inr ⟨h1, h2⟩)

theorem linkCPrint_head_not_frontier (D : Dissection N) (c : ℝ) {X Y : Plane} (hL : LinkCPrint D c X Y) :
    Y ∉ frontier D.target.carrier := by
  obtain ⟨hI, -, σ, -, -, -, -, -, ⟨i, m, -, -, h3⟩, -⟩ := hL
  rcases h3 with ⟨h1, t, ht, h2⟩ | ⟨h1, t, ht, h2⟩
  · exact head_not_frontier D hI ht (Or.inl ⟨h1, h2⟩)
  · exact head_not_frontier D hI ht (Or.inr ⟨h1, h2⟩)

/-- The tile vertices. -/
def VertSet (D : Dissection N) : Set Plane := {X | IsVert D X}

theorem vertSet_finite (D : Dissection N) : (VertSet D).Finite :=
  (Set.finite_range (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2)).subset
    (fun X ⟨i, k, h⟩ => ⟨(i, k), h⟩)

/-- The digraph `Gamma_c`: vertices = tile vertices, links = pairs `(X, Y)` with `LinkC D c X Y`; head = `Y`, tail = `X`. -/
def CLink (D : Dissection N) (c : ℝ) : Type := {p : VertSet D × VertSet D // LinkC D c p.1.1 p.2.1}

noncomputable instance (D : Dissection N) : Fintype (VertSet D) :=
  haveI := (vertSet_finite D).to_subtype
  Fintype.ofFinite _

noncomputable instance (D : Dissection N) (c : ℝ) : Fintype (CLink D c) :=
  haveI : Finite (CLink D c) := by unfold CLink; infer_instance
  Fintype.ofFinite _

/-- **`hbd`**: no link of `Gamma_c` ends at a vertex on the boundary of the target. -/
theorem hbd_cLinks (D : Dissection N) (c : ℝ) :
    ∀ v : VertSet D, v.1 ∈ frontier D.target.carrier →
      (Finset.univ.filter (fun l : CLink D c => l.1.2 = v)).card = 0 := by
  intro v hv
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l _ hl
  exact linkC_head_not_frontier D c l.2 (by rw [hl]; exact hv)

/-- **Degree step of Lemma 3.4 with `hbd` discharged**: if every head of a link of `Gamma_c` has a link leaving it (`hout`, printed Lemma 3.1) and at most one link enters any vertex
(`hin`), then no link of `Gamma_c` leaves a boundary vertex. -/
theorem cLinks_no_emanating (D : Dissection N) (c : ℝ)
    (hout : ∀ v : VertSet D, 1 ≤ (Finset.univ.filter (fun l : CLink D c => l.1.2 = v)).card →
      1 ≤ (Finset.univ.filter (fun l : CLink D c => l.1.1 = v)).card)
    (hin : ∀ v : VertSet D, (Finset.univ.filter (fun l : CLink D c => l.1.2 = v)).card ≤ 1)
    (v : VertSet D) (hv : v.1 ∈ frontier D.target.carrier) :
    (Finset.univ.filter (fun l : CLink D c => l.1.1 = v)).card = 0 :=
  Erdos634.Draft.BeesonRF21.no_link_from_boundary (fun l : CLink D c => l.1.2) (fun l => l.1.1)
    (fun v : VertSet D => v.1 ∈ frontier D.target.carrier) hout hin (hbd_cLinks D c) v hv

end Erdos634.Draft.BeesonRF23

#print axioms Erdos634.Draft.BeesonRF23.head_not_frontier
#print axioms Erdos634.Draft.BeesonRF23.linkC_head_not_frontier
#print axioms Erdos634.Draft.BeesonRF23.hbd_cLinks
#print axioms Erdos634.Draft.BeesonRF23.cLinks_no_emanating
