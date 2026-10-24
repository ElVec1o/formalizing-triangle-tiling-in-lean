import Erdos634.Draft.BeesonRF20D
import Erdos634.AngleSumDissection

/-!
# Beeson 1206.2229 v4, Lemma 16 (termination of a reverse arrow): arrow tail data, `Q` interior, spokes of the two terminal tiles (chunk E)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Definition 5, Lemma 16), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Definition 5 (b-arrow): the corpus has no notion of arrow.  Lemma 16 only reads the TAIL `Q` of a reverse arrow `PQ` (the end where the tiles have their `gamma` angles), so the formal
object is `RevArrowTail D kG b P Q sigma i3 i4 m3 m4`: two DISTINCT tiles `i3` (Side `sigma` of `PQ`) and `i4` (Side `!sigma`), each supported by `PQ` along its edge `m` (`Supp`), with that edge ending at `Q`,
of length `b` (a `b` edge), and with local angle `mA D kG = gamma` at `Q`.  The rest of Definition 5 (the other tiles of the arrow, the head, the placement of the alpha angles) is NOT used by
the printed proof of Lemma 16 and is not formalized.
* `gamma_gt_half`: `gamma > pi/2` (printed Lemma 5), from `3 alpha + 2 beta = pi`.
* `interior_of_two_big`, `tail_interior`: two tiles with an angle `> pi/2` at `Q` force `Q` interior to the target (the angle sum at a boundary point is at most `pi`).
* `arrow_spokes`: for any fan `F` at `Q` the two terminal tiles are sectors whose spokes along `PQ` are the `q`-spoke of the Side-`true` tile and the `p`-spoke of the Side-`false` tile, both of `nsq = b^2`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonL77 Erdos634.EdgeWordConversion
  Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonL82

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

theorem gamma_gt_half (D : CongruentDissection N) (kA kB kG : Fin 3)
    (hperm : (kB = kA + 1 ∧ kG = kA + 2) ∨ (kB = kA + 2 ∧ kG = kA + 1))
    (hrel : 3 * mA D kA + 2 * mA D kB = Real.pi) : Real.pi / 2 < mA D kG := by
  have hrot := mA_rot D kA
  have p0 := mA_pos D kA
  rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem target_localAngle_le_pi (D : Dissection N) {Q : Plane} (hQ : Q ∈ D.target.carrier)
    (hn : Q ∉ interior D.target.carrier) : D.target.localAngle Q ≤ Real.pi := by
  have hf : Q ∈ frontier D.target.carrier := ⟨subset_closure hQ, hn⟩
  by_cases hv : Q ∈ Set.range D.target.pts
  · obtain ⟨k, rfl⟩ := hv
    rw [Tri.localAngle_vertex]
    exact EuclideanGeometry.angle_le_pi _ _ _
  · rw [D.target.localAngle_frontier hf hv]

theorem interior_of_two_big (D : Dissection N) {Q : Plane} {i3 i4 : Fin N} (h34 : i3 ≠ i4) {g : ℝ} (hg : Real.pi / 2 < g)
    (h3 : (D.tile i3).localAngle Q = g) (h4 : (D.tile i4).localAngle Q = g) (hQ : Q ∈ D.target.carrier) :
    Q ∈ interior D.target.carrier := by
  by_contra hn
  have hle := target_localAngle_le_pi D hQ hn
  have hsum := D.sum_localAngle_eq Q
  have hsub : ({i3, i4} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (D.tile i).localAngle Q) hsub
    (fun i _ _ => (D.tile i).localAngle_nonneg Q)
  rw [Finset.sum_pair h34, h3, h4, hsum] at this
  linarith

/-- Tail data of a reverse `b`-arrow `PQ` (Definition 5, Lemma 16): see the module header. -/
def RevArrowTail (D : CongruentDissection N) (kG : Fin 3) (b : ℝ) (P Q : Plane) (σ : Bool) (i3 i4 : Fin N) (m3 m4 : Fin 3) : Prop :=
  P ≠ Q ∧ i3 ≠ i4 ∧
  (Supp D.toDissection P Q i3 m3 ∧ OnSide D.toDissection σ P Q i3 m3 ∧
    ((D.tile i3).pts (m3 + 1) = Q ∨ (D.tile i3).pts (m3 + 2) = Q) ∧ CEdge D.toDissection b i3 m3 ∧
    (D.tile i3).localAngle Q = mA D kG) ∧
  (Supp D.toDissection P Q i4 m4 ∧ OnSide D.toDissection (!σ) P Q i4 m4 ∧
    ((D.tile i4).pts (m4 + 1) = Q ∨ (D.tile i4).pts (m4 + 2) = Q) ∧ CEdge D.toDissection b i4 m4 ∧
    (D.tile i4).localAngle Q = mA D kG)

theorem tail_vertex {D : CongruentDissection N} {i : Fin N} {m : Fin 3} {Q : Plane}
    (h : (D.tile i).pts (m + 1) = Q ∨ (D.tile i).pts (m + 2) = Q) : ∃ k, (D.tile i).pts k = Q := by
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem tail_interior (D : CongruentDissection N) (kA kB kG : Fin 3)
    (hperm : (kB = kA + 1 ∧ kG = kA + 2) ∨ (kB = kA + 2 ∧ kG = kA + 1))
    (hrel : 3 * mA D kA + 2 * mA D kB = Real.pi) {b : ℝ} {P Q : Plane} {σ : Bool} {i3 i4 : Fin N} {m3 m4 : Fin 3}
    (hT : RevArrowTail D kG b P Q σ i3 i4 m3 m4) : Q ∈ interior D.target.carrier := by
  obtain ⟨-, h34, ⟨-, -, he3, -, ha3⟩, ⟨-, -, he4, -, ha4⟩⟩ := hT
  obtain ⟨k, hk⟩ := tail_vertex he3
  refine interior_of_two_big D.toDissection h34 (gamma_gt_half D kA kB kG hperm hrel) ha3 ha4 ?_
  rw [← hk]
  exact tile_subset_target D.toDissection i3 (subset_convexHull ℝ _ ⟨k, rfl⟩)

theorem arrow_spokes (D : CongruentDissection N) {kG : Fin 3} {b : ℝ} {P Q : Plane} {σ : Bool} {i3 i4 : Fin N} {m3 m4 : Fin 3}
    (hT : RevArrowTail D kG b P Q σ i3 i4 m3 m4) (F : ExtFan D.toDissection Q Empty) :
    ∃ x y : AtV D.toDissection Q, x.1 = i3 ∧ y.1 = i4 ∧
      (σ = true → Par (F.q x) (toV2 (P - Q)) ∧ nsq (F.q x) = b ^ 2 ∧ Par (F.p y) (toV2 (P - Q)) ∧ nsq (F.p y) = b ^ 2) ∧
      (σ = false → Par (F.p x) (toV2 (P - Q)) ∧ nsq (F.p x) = b ^ 2 ∧ Par (F.q y) (toV2 (P - Q)) ∧ nsq (F.q y) = b ^ 2) := by
  obtain ⟨hPQ, -, ⟨hS3, hO3, he3, hc3, -⟩, ⟨hS4, hO4, he4, hc4, -⟩⟩ := hT
  have hv3 := tail_vertex he3
  have hv4 := tail_vertex he4
  have mem3 : Q ∈ (D.tile i3).carrier := by
    obtain ⟨k, hk⟩ := hv3; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  have mem4 : Q ∈ (D.tile i4).carrier := by
    obtain ⟨k, hk⟩ := hv4; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  have s3 := supp_end D.toDissection F ⟨i3, mem3⟩ hPQ m3 hS3 he3 hv3 σ hO3
  have s4 := supp_end D.toDissection F ⟨i4, mem4⟩ hPQ m4 hS4 he4 hv4 (!σ) hO4
  have hc3' : dist ((D.tile i3).pts (m3 + 1)) ((D.tile i3).pts (m3 + 2)) = b := hc3
  have hc4' : dist ((D.tile i4).pts (m4 + 1)) ((D.tile i4).pts (m4 + 2)) = b := hc4
  refine ⟨⟨i3, mem3⟩, ⟨i4, mem4⟩, rfl, rfl, fun hσ => ?_, fun hσ => ?_⟩
  · subst hσ
    obtain ⟨a1, a2⟩ := s3.1 rfl
    obtain ⟨b1, b2⟩ := s4.2 rfl
    exact ⟨a1, by rw [a2, hc3'], b1, by rw [b2, hc4']⟩
  · subst hσ
    obtain ⟨a1, a2⟩ := s3.2 rfl
    obtain ⟨b1, b2⟩ := s4.1 rfl
    exact ⟨a1, by rw [a2, hc3'], b1, by rw [b2, hc4']⟩

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.gamma_gt_half
#print axioms Erdos634.Draft.BeesonRF20.interior_of_two_big
#print axioms Erdos634.Draft.BeesonRF20.tail_interior
#print axioms Erdos634.Draft.BeesonRF20.arrow_spokes
