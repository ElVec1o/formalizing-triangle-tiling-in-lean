import Mathlib
import Erdos634.Draft.BeesonMap22a
import Erdos634.EdgeWordConversion
import Erdos634.Draft.FluxValue

/-!
# VertexFan 4, part 7: the corner tile of a side of the target, its angle and its edge

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 7.5; arXiv 1206.2229 v4), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

For a side `k` of the target and an end `V` of it (`pts k` or `pts (k+1)`):
* `seg_endpoint`, `corner_edge`: some edge of the covering partition of the side (`Dissection.side_walk`) has `V` as an endpoint;
* `side_corner` (real `CongruentDissection`): there is a tile `i` with vertex `v` at `V`, model index `j` with `angleAt v = model.angleAt j`, and
  multiplicities `x, y, z` with `x a + y b + z c = |side|` (`a, b, c = sideLen D 0, 1, 2`) such that the corner edge (which lies on the side, is adjacent to
  `v`, hence has length `sideLen D m` for some `m != j + 1`, the side opposite vertex `j` being `sideLen D (j+1)`) is counted: `1 <= ![x,y,z] m`.
  This is the corner-tile fact that printed Lemma 7.5 uses ("the tile at `B` has its `b` or `c` edge on `AB`") and states without proof.
* `corner_decomp_with`: the corner angle of the target is the corner tile's angle plus a nonnegative integral combination of the model angles.
-/

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.BeesonMap22a

namespace Erdos634.BeesonFan4

theorem seg_endpoint {P0 P1 x y : Plane} (hP : P0 ≠ P1) (hx : x ∈ segment ℝ P0 P1) (hy : y ∈ segment ℝ P0 P1)
    (h : P0 ∈ segment ℝ x y) : x = P0 ∨ y = P0 := by
  rw [segment_eq_image'] at hx hy h
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := h
  have hd : P1 - P0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hP)
  have key : (s + u * (t - s)) • (P1 - P0) = 0 := by
    have : (P0 + s • (P1 - P0)) + u • ((P0 + t • (P1 - P0)) - (P0 + s • (P1 - P0))) - P0 = 0 :=
      sub_eq_zero.mpr hu
    rw [← this]; module
  have hc : s + u * (t - s) = 0 := by
    rcases smul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h hd
  by_cases hu' : u = 0
  · left
    subst hu'
    have : s = 0 := by simpa using hc
    subst this; simp
  · right
    have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu')
    have h1 : 0 ≤ s * (1 - u) := mul_nonneg hs0 (by linarith)
    have h2 : 0 ≤ u * t := mul_nonneg hu0 ht0
    have h3 : u * t = 0 := by nlinarith
    have : t = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hu'
      · exact h
    subst this; simp

theorem corner_edge {N : ℕ} (D : Dissection N) (k : Fin 3) {V : Plane}
    (hV : V = D.target.pts k ∨ V = D.target.pts (k + 1)) :
    ∃ part : Finset (Fin N × Fin 3),
      (∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
        = dist (D.target.pts k) (D.target.pts (k + 1))) ∧
      ∃ e ∈ part, (V = (D.tile e.1).pts e.2 ∨ V = (D.tile e.1).pts (e.2 + 1)) := by
  obtain ⟨part, hcov, -, hsum⟩ := D.side_walk k
  refine ⟨part, hsum, ?_⟩
  have hne : D.target.pts k ≠ D.target.pts (k + 1) := fun h => by
    have := D.target.indep.injective h
    revert this; fin_cases k <;> decide
  have hVseg : V ∈ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) := by
    rcases hV with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have hsub : ∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) := by
    intro e he
    rw [← hcov]
    exact Set.subset_iUnion₂ (s := fun e (_ : e ∈ part) => (D.tile e.1).edge e.2) e he
  have hmem := hVseg
  rw [← hcov] at hmem
  obtain ⟨e, he, hVe⟩ := Set.mem_iUnion₂.mp hmem
  refine ⟨e, he, ?_⟩
  have hx : (D.tile e.1).pts e.2 ∈ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) :=
    hsub e he (left_mem_segment ℝ _ _)
  have hy : (D.tile e.1).pts (e.2 + 1) ∈ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) :=
    hsub e he (right_mem_segment ℝ _ _)
  have hVe' : V ∈ segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := hVe
  rcases hV with rfl | rfl
  · rcases seg_endpoint hne hx hy hVe' with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rw [segment_symm] at hx hy
    rcases seg_endpoint hne.symm hx hy hVe' with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem fin3_a : ∀ l : Fin 3, l + 2 + 1 = l := by decide
theorem fin3_b : ∀ l : Fin 3, l + 2 + 2 = l + 1 := by decide
theorem fin3_c : ∀ q : Fin 3, q + 1 + 1 = q + 2 := by decide
theorem fin3_d : ∀ l : Fin 3, l + 2 ≠ l := by decide
theorem fin3_e : ∀ l : Fin 3, l + 2 ≠ l + 1 := by decide

theorem count_witness {ι : Type*} (S : Finset ι) (g : ι → ℝ) (A B C : ℝ)
    (h : ∀ e ∈ S, g e = A ∨ g e = B ∨ g e = C) (e0 : ι) (he0 : e0 ∈ S) (m : Fin 3)
    (hm : g e0 = ![A, B, C] m) :
    ∃ x y z : ℕ, ∑ e ∈ S, g e = x * A + y * B + z * C ∧ 1 ≤ ![x, y, z] m := by
  classical
  have h' : ∀ e ∈ S, g e = 0 ∨ g e = A ∨ g e = B ∨ g e = C := fun e he => Or.inr (h e he)
  have h'' : ∀ e ∈ S, g e = 0 ∨ g e = B ∨ g e = C ∨ g e = A := fun e he => by
    rcases h e he with h | h | h <;> simp [h]
  have h''' : ∀ e ∈ S, g e = 0 ∨ g e = A ∨ g e = C ∨ g e = B := fun e he => by
    rcases h e he with h | h | h <;> simp [h]
  fin_cases m
  · simp at hm
    obtain ⟨x, y, z, hs, hz⟩ := sum_with_C S g B C A h'' e0 he0 hm
    exact ⟨z, x, y, by rw [hs]; ring, by simpa using hz⟩
  · simp at hm
    obtain ⟨x, y, z, hs, hz⟩ := sum_with_C S g A C B h''' e0 he0 hm
    exact ⟨x, z, y, by rw [hs]; ring, by simpa using hz⟩
  · simp at hm
    obtain ⟨x, y, z, hs, hz⟩ := sum_with_C S g A B C h' e0 he0 hm
    exact ⟨x, y, z, hs, by simpa using hz⟩

theorem side_corner {N : ℕ} (D : CongruentDissection N) (k : Fin 3) {V : Plane}
    (hV : V = D.target.pts k ∨ V = D.target.pts (k + 1)) :
    ∃ (i : Fin N) (v j : Fin 3) (x y z : ℕ), (D.tile i).pts v = V ∧
      (D.tile i).angleAt v = D.model.angleAt j ∧
      (x : ℝ) * sideLen D 0 + y * sideLen D 1 + z * sideLen D 2
        = dist (D.target.pts k) (D.target.pts (k + 1)) ∧
      ∃ m : Fin 3, m ≠ j + 1 ∧ 1 ≤ ![x, y, z] m := by
  classical
  obtain ⟨part, hsum, e0, he0, hVe⟩ := corner_edge D.toDissection k hV
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent e0.1).exists_perm
  set i := e0.1 with hi
  set l := e0.2 with hl
  -- the vertex of the tile at V
  obtain ⟨v, hv, hvl⟩ : ∃ v : Fin 3, (D.tile i).pts v = V ∧ (v = l ∨ v = l + 1) := by
    rcases hVe with h | h
    · exact ⟨l, h.symm, Or.inl rfl⟩
    · exact ⟨l + 1, h.symm, Or.inr rfl⟩
  -- the corner edge has the length of the side opposite model vertex (σ (l+2))
  have hlen : dist ((D.tile i).pts l) ((D.tile i).pts (l + 1)) = sideLen D (σ (l + 2) + 1) := by
    have h1 := (hσ (l + 2)).2
    have e1 : dist ((D.tile i).pts l) ((D.tile i).pts (l + 1)) = (D.tile i).oppLen (l + 2) := by
      unfold Erdos634.Geometry.Tri.oppLen
      rw [fin3_a, fin3_b]
    rw [e1, h1]
    unfold Erdos634.Geometry.Tri.oppLen sideLen
    rw [fin3_c]
  have hall : ∀ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = sideLen D 0 ∨
      dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = sideLen D 1 ∨
      dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = sideLen D 2 :=
    fun e _ => edge_length_trichotomy D e.1 e.2
  obtain ⟨x, y, z, hs, hz⟩ := count_witness part
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    (sideLen D 0) (sideLen D 1) (sideLen D 2) hall e0 he0 (σ (l + 2) + 1)
    (by
      show dist ((D.tile i).pts l) ((D.tile i).pts (l + 1)) = _
      rw [hlen]
      generalize σ (l + 2) + 1 = q
      fin_cases q <;> rfl)
  refine ⟨i, v, σ v, x, y, z, hv, (hσ v).1, by rw [← hsum]; simpa using hs.symm, σ (l + 2) + 1, ?_, hz⟩
  -- m = σ(l+2)+1 ≠ σ v + 1  because  l+2 ≠ v
  intro hm
  have h1 : σ (l + 2) = σ v := add_right_cancel hm
  have h2 : l + 2 = v := σ.injective h1
  rcases hvl with h | h
  · rw [h] at h2; exact fin3_d l h2
  · rw [h] at h2; exact fin3_e l h2

theorem corner_decomp_with {N : ℕ} (D : CongruentDissection N) (c : Fin 3) (i : Fin N) :
    ∃ x y z : ℕ, tA D c = (D.tile i).localAngle (D.target.pts c) + ((x : ℝ) * mA D 0 + y * mA D 1 + z * mA D 2) := by
  classical
  have hsum := D.sum_localAngle_eq (D.target.pts c)
  rw [D.target.localAngle_vertex c] at hsum
  have hlt : tA D c < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.target c
  have hcases : ∀ e ∈ (Finset.univ.erase i : Finset (Fin N)),
      (D.tile e).localAngle (D.target.pts c) = 0 ∨ (D.tile e).localAngle (D.target.pts c) = mA D 0 ∨
      (D.tile e).localAngle (D.target.pts c) = mA D 1 ∨ (D.tile e).localAngle (D.target.pts c) = mA D 2 := by
    intro e _
    have hle : (D.tile e).localAngle (D.target.pts c) ≤ tA D c := by
      have := Finset.single_le_sum (f := fun i => (D.tile i).localAngle (D.target.pts c))
        (fun i _ => (D.tile i).localAngle_nonneg _) (Finset.mem_univ e)
      simp only at this
      unfold tA; linarith
    have hpi := Real.pi_pos
    rcases tile_localAngle_cases D e (D.target.pts c) with h | h | h | h | h | h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
    · exfalso; linarith
    · exfalso; linarith
    · left; exact h
  obtain ⟨x, y, z, hxyz⟩ := Erdos634.PinPlumbing.sum_of_values_real (Finset.univ.erase i)
    (fun e => (D.tile e).localAngle (D.target.pts c)) _ _ _ hcases
  refine ⟨x, y, z, ?_⟩
  rw [← Finset.add_sum_erase Finset.univ (fun e => (D.tile e).localAngle (D.target.pts c)) (Finset.mem_univ i)] at hsum
  unfold tA
  linarith

end Erdos634.BeesonFan4

#print axioms Erdos634.BeesonFan4.seg_endpoint
#print axioms Erdos634.BeesonFan4.corner_edge
#print axioms Erdos634.BeesonFan4.count_witness
#print axioms Erdos634.BeesonFan4.side_corner
#print axioms Erdos634.BeesonFan4.corner_decomp_with
