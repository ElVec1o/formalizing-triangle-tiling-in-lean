import Erdos634.Draft.BeesonRF20J

/-!
# Beeson 1206.2229 v4, Lemma 16 (termination of a reverse arrow): assembled statement (chunk K)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Definition 5, Lemmas 15, 16), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`lemma16_pattern`.  Data: the hypotheses of printed Lemma 15 (`3 alpha + 2 beta = pi`, `alpha/pi` irrational, no `a`-relation, `a = sideLen D 2`), the tail `Q` of a reverse arrow `PQ`
(`RevArrowTail`, chunk E: two distinct terminal tiles with `gamma` at `Q` and `b` edges on `PQ`), and "no line of the tiling passes through `Q`" (`hNL`; printed in the proof of Lemma 16, here an
explicit hypothesis).  Conclusion: `Q` is an interior point with a fan `F`, all tiles at `Q` have a vertex there with angle `alpha, beta` or `gamma` (class `g`), and
* either the type is `(0,1,3)` ("hatchet") and two consecutive sectors, one `beta` and one `gamma`, have on their common ray a `c` edge against a `b` edge;
* or the type is `(2,2,2)` ("mace") and the four sectors after the two terminal tiles have classes `(beta, alpha, alpha, beta)`.

DISCREPANCY WITH THE PRINT (for the author): the print says the `c` edge lies "against the b edge of one of the two terminal tiles".  The terminal tiles have their `b` edges on the common ray
`PQ` (against each other) and their `a` edges on the outer rays; in the hatchet the `c` edge of the `beta` tile lies against the `b` edge of the THIRD `gamma` tile (the pair `(w1, w2)` of the
conclusion), not a terminal tile.  In the mace, the forced angle order `(gamma, gamma, beta, alpha, alpha, beta)` has `gamma + beta + alpha = pi` between the first terminal ray and the 4th spoke, so
the extension of `PQ` beyond `Q` carries a spoke (by hand); the arrow then continues, contradicting termination, and the printed second mace configuration `(beta, beta, alpha, alpha)` is not
consistent with the `a`-edges of the terminal tiles.  Both points are hand arguments here; only the class patterns are in Lean.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonL77 Erdos634.EdgeWordConversion
  Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

theorem lemma16_pattern (D : CongruentDissection N) (kA kB kG : Fin 3)
    (hperm : (kB = kA + 1 ∧ kG = kA + 2) ∨ (kB = kA + 2 ∧ kG = kA + 1))
    (hrel : 3 * mA D kA + 2 * mA D kB = Real.pi) (hirr : ¬ ∃ q : ℚ, mA D kA = (q : ℝ) * Real.pi)
    (ha : sideLen D 2 = sd D kA) (hno : NoRelation D)
    {P Q : Plane} {σ : Bool} {i3 i4 : Fin N} {m3 m4 : Fin 3}
    (hT : RevArrowTail D kG (sd D kB) P Q σ i3 i4 m3 m4)
    (hNL : ∀ U R : Plane, InternalSeg D.toDissection U R → Q ∉ openSegment ℝ U R) :
    Q ∈ interior D.target.carrier ∧ ∃ F : ExtFan D.toDissection Q Empty, ∃ g : AtV D.toDissection Q → Fin 3,
      (∀ s, (∃ k, (D.tile s.1).pts k = Q) ∧ (D.tile s.1).localAngle Q = mA D (g s)) ∧
      (((Finset.univ.filter (fun s => g s = kA)).card = 0 ∧ (Finset.univ.filter (fun s => g s = kB)).card = 1 ∧
          (Finset.univ.filter (fun s => g s = kG)).card = 3 ∧
          ∃ m : ℕ, ∃ y z : AtV D.toDissection Q, F.e m = Sum.inl y ∧ F.e (m + 1) = Sum.inl z ∧
            ((g y = kB ∧ g z = kG) ∨ (g y = kG ∧ g z = kB)) ∧
            ((nsq (F.q y) = sd D kB ^ 2 ∧ nsq (F.p z) = sd D kG ^ 2) ∨ (nsq (F.q y) = sd D kG ^ 2 ∧ nsq (F.p z) = sd D kB ^ 2))) ∨
       ((Finset.univ.filter (fun s => g s = kA)).card = 2 ∧ (Finset.univ.filter (fun s => g s = kB)).card = 2 ∧
          (Finset.univ.filter (fun s => g s = kG)).card = 2 ∧
          ∃ t : ℕ, ∃ w1 w2 w3 w4 : AtV D.toDissection Q, F.e (t + 2) = Sum.inl w1 ∧ F.e (t + 3) = Sum.inl w2 ∧
            F.e (t + 4) = Sum.inl w3 ∧ F.e (t + 5) = Sum.inl w4 ∧ g w1 = kB ∧ g w2 = kA ∧ g w3 = kA ∧ g w4 = kB)) := by
  classical
  have hQ := tail_interior D kA kB kG hperm hrel hT
  obtain ⟨hPQ, h34, ⟨hS3, hO3, he3, hc3, ha3⟩, ⟨hS4, hO4, he4, hc4, ha4⟩⟩ := hT
  have hT := (⟨hPQ, h34, ⟨hS3, hO3, he3, hc3, ha3⟩, ⟨hS4, hO4, he4, hc4, ha4⟩⟩ :
    RevArrowTail D kG (sd D kB) P Q σ i3 i4 m3 m4)
  obtain ⟨k3, hk3⟩ := tail_vertex he3
  obtain ⟨F⟩ := extFan_interior D.toDissection Q ⟨i3, k3, hk3⟩ hQ
  obtain ⟨x, y, hx3, hy4, hσT, hσF⟩ := arrow_spokes D hT F
  have hxy : x ≠ y := fun h => h34 (hx3.symm.trans ((congrArg Subtype.val h).trans hy4))
  have hxa : (D.tile x.1).localAngle Q = mA D kG := by rw [hx3]; exact ha3
  have hya : (D.tile y.1).localAngle Q = mA D kG := by rw [hy4]; exact ha4
  obtain ⟨g, hg, hcnt⟩ := fan_type D kA kB kG hperm hrel hirr F hxy hxa hya
  refine ⟨hQ, F, g, hg, ?_⟩
  have hrel' := hrel_of_perm D kA kB kG hperm hrel
  have hinj := angles_inj D kA hrel' hirr
  obtain ⟨sB, sG⟩ : sd D kB ≠ sd D kA ∧ sd D kG ≠ sd D kA := by
    obtain ⟨s1, s2⟩ := sd_ne D kA hinj
    rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨s1, s2⟩
    · rw [h1, h2]; exact ⟨s2, s1⟩
  have hab : sd D kA ^ 2 ≠ sd D kB ^ 2 := sq_ne_of_ne' dist_nonneg dist_nonneg sB.symm
  have hac : sd D kA ^ 2 ≠ sd D kG ^ 2 := sq_ne_of_ne' dist_nonneg dist_nonneg sG.symm
  have hlen := fun s => class_lengths D kA kB kG hperm hinj F s (hg s).1 (g s) (hg s).2
  have hall0 : ∀ k kA : Fin 3, k = kA ∨ k = kA + 1 ∨ k = kA + 2 := by decide
  have hall1 : ∀ k kA : Fin 3, k = kA ∨ k = kA + 2 ∨ k = kA + 1 := by decide
  have hn0 : ∀ kA : Fin 3, kA ≠ kA + 1 ∧ kA ≠ kA + 2 ∧ kA + 1 ≠ kA + 2 := by decide
  have hn1' : ∀ kA : Fin 3, kA ≠ kA + 2 ∧ kA ≠ kA + 1 ∧ kA + 2 ≠ kA + 1 := by decide
  have hall : ∀ k : Fin 3, k = kA ∨ k = kB ∨ k = kG := by
    rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · intro k; rw [h1, h2]; exact hall0 k kA
    · intro k; rw [h1, h2]; exact hall1 k kA
  have hn1 : kA ≠ kB ∧ kA ≠ kG ∧ kB ≠ kG := by
    rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hn0 kA
    · rw [h1, h2]; exact hn1' kA
  obtain ⟨n1, n2, n3⟩ := hn1
  have hnm : ∀ y' z' : AtV D.toDissection Q, Par (F.p z') (F.q y') →
      ¬ ((nsq (F.q y') = sd D kA ^ 2 ∧ nsq (F.p z') ≠ sd D kA ^ 2) ∨
        (nsq (F.q y') ≠ sd D kA ^ 2 ∧ nsq (F.p z') = sd D kA ^ 2)) := by
    intro y' z' hpar hmm
    rw [← ha] at hmm
    exact tail_no_mismatch D kA kB kG hperm hrel hirr ha hno hQ F hxy hxa hya hNL y' z' (hg y').1 (hg z').1 hpar hmm
  have hgx : g x = kG := hinj _ _ (((hg x).2).symm.trans hxa)
  have hgy : g y = kG := hinj _ _ (((hg y).2).symm.trans hya)
  have key : ∀ u v : AtV D.toDissection Q, g u = kG → g v = kG → Par (F.q u) (toV2 (P - Q)) →
      nsq (F.q u) = sd D kB ^ 2 → Par (F.p v) (toV2 (P - Q)) → nsq (F.p v) = sd D kB ^ 2 →
      (((Finset.univ.filter (fun s => g s = kA)).card = 0 ∧ (Finset.univ.filter (fun s => g s = kB)).card = 1 ∧
          (Finset.univ.filter (fun s => g s = kG)).card = 3 ∧
          ∃ m : ℕ, ∃ y z : AtV D.toDissection Q, F.e m = Sum.inl y ∧ F.e (m + 1) = Sum.inl z ∧
            ((g y = kB ∧ g z = kG) ∨ (g y = kG ∧ g z = kB)) ∧
            ((nsq (F.q y) = sd D kB ^ 2 ∧ nsq (F.p z) = sd D kG ^ 2) ∨ (nsq (F.q y) = sd D kG ^ 2 ∧ nsq (F.p z) = sd D kB ^ 2))) ∨
       ((Finset.univ.filter (fun s => g s = kA)).card = 2 ∧ (Finset.univ.filter (fun s => g s = kB)).card = 2 ∧
          (Finset.univ.filter (fun s => g s = kG)).card = 2 ∧
          ∃ t : ℕ, ∃ w1 w2 w3 w4 : AtV D.toDissection Q, F.e (t + 2) = Sum.inl w1 ∧ F.e (t + 3) = Sum.inl w2 ∧
            F.e (t + 4) = Sum.inl w3 ∧ F.e (t + 5) = Sum.inl w4 ∧ g w1 = kB ∧ g w2 = kA ∧ g w3 = kA ∧ g w4 = kB)) := by
    intro u v hgu hgv hqu hbu hpv hbv
    obtain ⟨t, -, het⟩ := F.hsurj (Sum.inl u)
    have hv := next_eq F t u v het hqu hpv
    rcases hcnt with ⟨h0, h1, h3⟩ | ⟨h2a, h2b, h2c⟩
    · left
      obtain ⟨m, y, z, hy, hz, hc1, hc2⟩ := hatchet_core F g kA kB kG hall n1 n2 n3 (sd D kA ^ 2) (sd D kB ^ 2) (sd D kG ^ 2)
        hab hac (fun s => (hlen s).2.1) (fun s => (hlen s).2.2) hnm h0 h1 h3 u v hgu hgv hbu hbv t het hv
      exact ⟨h0, h1, h3, m, y, z, hy, hz, hc1, hc2⟩
    · right
      obtain ⟨w1, w2, w3, w4, e1, e2, e3, e4, c1, c2, c3, c4⟩ := mace_core F g kA kB kG hall n1 n2 n3 (sd D kA ^ 2)
        (sd D kB ^ 2) (sd D kG ^ 2) hab hac (fun s => (hlen s).1) (fun s => (hlen s).2.2) hnm h2a h2b h2c u v hgu hgv hbu hbv
        t het hv
      exact ⟨h2a, h2b, h2c, t, w1, w2, w3, w4, e1, e2, e3, e4, c1, c2, c3, c4⟩
  cases σ
  · obtain ⟨a1, a2, b1, b2⟩ := hσF rfl
    exact key y x hgy hgx b1 b2 a1 a2
  · obtain ⟨a1, a2, b1, b2⟩ := hσT rfl
    exact key x y hgx hgy a1 a2 b1 b2

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.lemma16_pattern
