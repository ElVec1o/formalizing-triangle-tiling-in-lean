import Erdos634.Draft.BeesonL71G

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk H: the two end spokes of the half-fan, with orientation and length label

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`edge_orient`: for a tile `x` of the counterclockwise fan `F` at `V` with `V = pts j` and a second vertex `W = pts j'` with `W - V` positively
parallel to `d`, and `Z = pts m` the third vertex: if `crs d (Z - V) < 0` then the `q`-spoke is the `W`-spoke (`Par (F.q x) d`, `nsq = |VW|^2`);
if `0 < crs d (Z - V)` it is the `p`-spoke.  Corollaries `supp_end` (the tile on `XY`, `d = X - V`) and `ext_end` (the extension tile,
`d = V - X`) in terms of `OnSide`.
-/

namespace Erdos634.Draft.BeesonL71

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem edge_orient (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V)
    (hv : ∃ k, (D.tile x.1).pts k = V) (j j' m : Fin 3) (hj : (D.tile x.1).pts j = V) (hjj : j' ≠ j) (hmj : m ≠ j) (hmj' : m ≠ j')
    {d : V2} (hd : Par (toV2 ((D.tile x.1).pts j' - V)) d) :
    (crs d (toV2 ((D.tile x.1).pts m - V)) < 0 →
        Par (F.q x) d ∧ nsq (F.q x) = dist ((D.tile x.1).pts j') V ^ 2) ∧
      (0 < crs d (toV2 ((D.tile x.1).pts m - V)) →
        Par (F.p x) d ∧ nsq (F.p x) = dist ((D.tile x.1).pts j') V ^ 2) := by
  obtain ⟨k, mp, mq, hk, hmp, hmq, hpq, hp, hq, hnp, hnq⟩ := tile_sector_edges F x hv
  have hinj := (D.tile x.1).indep.injective
  have hok := crs_nonneg_of_secOK (F.hok x)
  have hjk : j = k := hinj (hj.trans hk.symm)
  subst hjk
  rcases fin3_split j m j' mp mq hmj hjj hmj' hmp hmq hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpZ : F.p x = toV2 ((D.tile x.1).pts m - V) := by rw [← hp, h1]
    have hqW : F.q x = toV2 ((D.tile x.1).pts j' - V) := by rw [← hq, h2]
    have hqd : Par (F.q x) d := by rw [hqW]; exact hd
    have hA := sign_A (zs := F.p x) hqd hok
    rw [hpZ] at hA
    refine ⟨fun _ => ⟨hqd, ?_⟩, fun h => absurd hA (not_le.mpr h)⟩
    rw [hnq, h2]
  · have hpW : F.p x = toV2 ((D.tile x.1).pts j' - V) := by rw [← hp, h1]
    have hqZ : F.q x = toV2 ((D.tile x.1).pts m - V) := by rw [← hq, h2]
    have hpd : Par (F.p x) d := by rw [hpW]; exact hd
    have hB := sign_B (zs := F.q x) hpd hok
    rw [hqZ] at hB
    refine ⟨fun h => absurd hB (not_le.mpr h), fun _ => ⟨hpd, ?_⟩⟩
    rw [hnp, h1]

/-- The tile supported by `XY` at `V = Y`: on Side `true` its `XY`-spoke is `q`, on Side `false` it is `p`; its `nsq` is the squared edge length. -/
theorem supp_end (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V)
    {X : Plane} (hXV : X ≠ V) (m : Fin 3) (hs : Supp D X V x.1 m)
    (hend : (D.tile x.1).pts (m + 1) = V ∨ (D.tile x.1).pts (m + 2) = V) (hv : ∃ k, (D.tile x.1).pts k = V) (σ : Bool)
    (hside : OnSide D σ X V x.1 m) :
    (σ = true → Par (F.q x) (toV2 (X - V)) ∧ nsq (F.q x) = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) ^ 2) ∧
    (σ = false → Par (F.p x) (toV2 (X - V)) ∧ nsq (F.p x) = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) ^ 2) := by
  have hinj := (D.tile x.1).indep.injective
  have n1 : m + 2 ≠ m + 1 := (by decide : ∀ m : Fin 3, m + 2 ≠ m + 1) m
  have n2 : m + 1 ≠ m + 2 := (by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m
  have m1 : m ≠ m + 1 := (by decide : ∀ m : Fin 3, m ≠ m + 1) m
  have m2 : m ≠ m + 2 := (by decide : ∀ m : Fin 3, m ≠ m + 2) m
  have hcr := crX_eq X V ((D.tile x.1).pts m)
  have hside' : (σ = true → 0 < crX X V ((D.tile x.1).pts m)) ∧ (σ = false → crX X V ((D.tile x.1).pts m) < 0) := by
    constructor <;> intro h <;> subst h <;> simpa [OnSide] using hside
  have gen : ∀ j j' : Fin 3, (D.tile x.1).pts j = V → j' ≠ j → m ≠ j → m ≠ j' → (D.tile x.1).pts j' ∈ segment ℝ X V →
      dist ((D.tile x.1).pts j') V = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) →
      (σ = true → Par (F.q x) (toV2 (X - V)) ∧ nsq (F.q x) = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) ^ 2) ∧
      (σ = false → Par (F.p x) (toV2 (X - V)) ∧ nsq (F.p x) = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) ^ 2) := by
    intro j j' hj hjj hmj hmj' hW hdist
    have hWV : (D.tile x.1).pts j' ≠ V := fun h => hjj (hinj (h.trans hj.symm))
    have hpar := par_of_mem_segment hXV hW hWV
    have key := edge_orient D F x hv j j' m hj hjj hmj hmj' hpar
    rw [hdist] at key
    constructor
    · intro hσ
      apply key.1
      have := hside'.1 hσ
      rw [hcr] at this; linarith
    · intro hσ
      apply key.2
      have := hside'.2 hσ
      rw [hcr] at this; linarith
  rcases hend with he | he
  · refine gen (m + 1) (m + 2) he n1 m1 m2 hs.2 ?_
    exact (congrArg (dist _) he.symm).trans (dist_comm _ _)
  · refine gen (m + 2) (m + 1) he n2 m2 m1 hs.1 ?_
    exact congrArg (dist _) he.symm

theorem crs_neg_left (u v : V2) : crs (-u.1, -u.2) v = - crs u v := by unfold crs; ring

/-- The extension tile (edge `m` continues `XY` beyond `V`): on Side `true` its spoke along `V - X` is `p`, on Side `false` it is `q`. -/
theorem ext_end (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V)
    {X : Plane} (hXV : X ≠ V) (m : Fin 3) (hv : ∃ k, (D.tile x.1).pts k = V) (σ : Bool)
    (hside : OnSide D σ X V x.1 m)
    (hex : ((D.tile x.1).pts (m + 1) = V ∧ ∃ t : ℝ, 0 < t ∧ (D.tile x.1).pts (m + 2) = V + t • (V - X)) ∨
      ((D.tile x.1).pts (m + 2) = V ∧ ∃ t : ℝ, 0 < t ∧ (D.tile x.1).pts (m + 1) = V + t • (V - X))) :
    (σ = true → Par (F.p x) (toV2 (V - X)) ∧ nsq (F.p x) = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) ^ 2) ∧
    (σ = false → Par (F.q x) (toV2 (V - X)) ∧ nsq (F.q x) = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) ^ 2) := by
  have n1 : m + 2 ≠ m + 1 := (by decide : ∀ m : Fin 3, m + 2 ≠ m + 1) m
  have n2 : m + 1 ≠ m + 2 := (by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m
  have m1 : m ≠ m + 1 := (by decide : ∀ m : Fin 3, m ≠ m + 1) m
  have m2 : m ≠ m + 2 := (by decide : ∀ m : Fin 3, m ≠ m + 2) m
  have hcr := crX_eq X V ((D.tile x.1).pts m)
  have hneg : toV2 (V - X) = (-(toV2 (X - V)).1, -(toV2 (X - V)).2) := by simp [toV2]
  have hside' : (σ = true → 0 < crX X V ((D.tile x.1).pts m)) ∧ (σ = false → crX X V ((D.tile x.1).pts m) < 0) := by
    constructor <;> intro h <;> subst h <;> simpa [OnSide] using hside
  have gen : ∀ j j' : Fin 3, (D.tile x.1).pts j = V → j' ≠ j → m ≠ j → m ≠ j' → ∀ t : ℝ, 0 < t →
      (D.tile x.1).pts j' = V + t • (V - X) →
      dist ((D.tile x.1).pts j') V = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) →
      (σ = true → Par (F.p x) (toV2 (V - X)) ∧ nsq (F.p x) = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) ^ 2) ∧
      (σ = false → Par (F.q x) (toV2 (V - X)) ∧ nsq (F.q x) = dist ((D.tile x.1).pts (m + 1)) ((D.tile x.1).pts (m + 2)) ^ 2) := by
    intro j j' hj hjj hmj hmj' t ht hW hdist
    have hpar := par_ext hXV ht hW
    have key := edge_orient D F x hv j j' m hj hjj hmj hmj' hpar
    rw [hdist] at key
    have hc : crs (toV2 (V - X)) (toV2 ((D.tile x.1).pts m - V)) = crX X V ((D.tile x.1).pts m) := by
      rw [hcr, hneg, crs_neg_left]
    constructor
    · intro hσ
      apply key.2
      have := hside'.1 hσ
      rw [hc]; exact this
    · intro hσ
      apply key.1
      have := hside'.2 hσ
      rw [hc]; exact this
  rcases hex with ⟨he, t, ht, hW⟩ | ⟨he, t, ht, hW⟩
  · refine gen (m + 1) (m + 2) he n1 m1 m2 t ht hW ?_
    exact (congrArg (dist _) he.symm).trans (dist_comm _ _)
  · refine gen (m + 2) (m + 1) he n2 m2 m1 t ht hW ?_
    exact congrArg (dist _) he.symm

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.edge_orient
#print axioms Erdos634.Draft.BeesonL71.supp_end
#print axioms Erdos634.Draft.BeesonL71.ext_end
