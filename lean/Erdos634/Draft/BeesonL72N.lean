import Erdos634.Draft.BeesonL72M
import Erdos634.Draft.BeesonL72Graph

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (ii): in-degree = out-degree = 1 on the link graph `Gamma_c`, CONDITIONAL on (i)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

The nodes are the vertices of the tiling (`VertTiling D`, a finite type); the links are `LinkC'`.  `lemma72_ii` takes Lemma 7.2 (i) ("every link `PQ` is followed by a link `QR`") as the
hypothesis `h_i` and returns the printed (ii): every node with an incoming link has in-degree = out-degree = 1.  The in-degree bound is the proved
`linkC'_in_degree`.  (i) itself is NOT proved (wall walk along the a/c ray + the no-relation exclusion; see PROGRESS_L71.md).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.BeesonL72

namespace Erdos634.Draft.BeesonL72

variable {N : ℕ}

/-- the vertices of the tiling, as a type -/
def VertTiling (D : Dissection N) : Type := {P : Plane // IsVert D P}

noncomputable instance (D : Dissection N) : Fintype (VertTiling D) := by
  classical
  have : Set.Finite {P : Plane | IsVert D P} := by
    have h : {P : Plane | IsVert D P} = Set.range (fun ik : Fin N × Fin 3 => (D.tile ik.1).pts ik.2) := by
      ext P; constructor
      · rintro ⟨i, k, hk⟩; exact ⟨(i, k), hk⟩
      · rintro ⟨⟨i, k⟩, hk⟩; exact ⟨i, k, hk⟩
    rw [h]; exact Set.finite_range _
  exact this.fintype

theorem lemma72_ii (D : CongruentDissection N) {c : ℝ} (hc0 : 0 ≤ c)
    (h_i : ∀ P Q : Plane, LinkC' D.toDissection c P Q → ∃ R, LinkC' D.toDissection c Q R)
    {P Q : Plane} (hL : LinkC' D.toDissection c P Q) :
    ∃ (hP : IsVert D.toDissection P) (hQ : IsVert D.toDissection Q),
      indeg (fun a b : VertTiling D.toDissection => LinkC' D.toDissection c a.1 b.1) ⟨Q, hQ⟩ = 1 ∧
      outdeg (fun a b : VertTiling D.toDissection => LinkC' D.toDissection c a.1 b.1) ⟨Q, hQ⟩ = 1 := by
  classical
  have hP : IsVert D.toDissection P := hL.1.2.1
  have hQ : IsVert D.toDissection Q := hL.1.2.2.1
  refine ⟨hP, hQ, ?_⟩
  set E : VertTiling D.toDissection → VertTiling D.toDissection → Prop := fun a b => LinkC' D.toDissection c a.1 b.1 with hE
  have hin : ∀ Q', indeg E Q' ≤ 1 := by
    intro Q'
    unfold indeg
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' : E a Q' := (Finset.mem_filter.mp ha).2
    have hb' : E b Q' := (Finset.mem_filter.mp hb).2
    exact Subtype.ext (linkC'_in_degree D hc0 hb' ha')
  have hi : ∀ a b, E a b → ∃ R, E b R := by
    intro a b hab
    obtain ⟨R, hR⟩ := h_i a.1 b.1 hab
    exact ⟨⟨R, hR.1.2.2.1⟩, hR⟩
  exact in_out_one E hin hi (P := ⟨P, hP⟩) (Q := ⟨Q, hQ⟩) hL

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.lemma72_ii
