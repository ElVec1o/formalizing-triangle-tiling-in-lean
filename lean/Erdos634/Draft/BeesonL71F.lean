import Erdos634.Draft.BeesonL71E

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk F: orientation of the tile supported by `XY` in the fan, and opposite spokes

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `wd_opposite`: two spokes with `crs = 0`, `dt < 0` (opposite rays) make an angle `pi`.
* `opposite_of_par`: spokes `Par` to `d` and to `-d` are opposite.
* `supp_orient`: a tile `x` of the (counterclockwise) fan `F` at `V` with its edge `m` on `XY` ending at `V` and lying on Side `sigma` of `XY`
  (`OnSide`; `true` = cross product positive) has its spoke along `X - V` equal to `q` when `sigma = true` and `p` when `sigma = false`.
-/

namespace Erdos634.Draft.BeesonL71

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem wd_opposite {p q : V2} (h1 : crs p q = 0) (h2 : dt p q < 0) : wd p q = Real.pi := by
  unfold wd
  have : (⟨dt p q, crs p q⟩ : ℂ) = ⟨dt p q, 0⟩ := by rw [h1]
  rw [this]
  exact Complex.arg_eq_pi_iff.mpr ⟨h2, rfl⟩

theorem opposite_of_par {s t d : V2} (hs : Par s d) (ht : Par t (-d.1, -d.2)) : crs s t = 0 ∧ dt s t < 0 := by
  obtain ⟨c1, hc1, hs'⟩ := hs.smul
  obtain ⟨c2, hc2, ht'⟩ := ht.smul
  have hn : 0 < nsq d := nsq_pos hs.ne_right
  rw [hs', ht']
  refine ⟨by unfold crs; ring, ?_⟩
  unfold dt; unfold nsq at hn
  nlinarith [mul_pos hc1 hc2]

theorem crX_eq (X V Z : Plane) : crX X V Z = - crs (toV2 (X - V)) (toV2 (Z - V)) := by
  unfold crX crs; simp [toV2]; ring

theorem sign_A {ws zs d : V2} (h : Par ws d) (hs : 0 ≤ crs zs ws) : crs d zs ≤ 0 := by
  obtain ⟨c, hc, h'⟩ := h.smul
  rw [h'] at hs; unfold crs at hs ⊢
  nlinarith

theorem sign_B {ws zs d : V2} (h : Par ws d) (hs : 0 ≤ crs ws zs) : 0 ≤ crs d zs := by
  obtain ⟨c, hc, h'⟩ := h.smul
  rw [h'] at hs; unfold crs at hs ⊢
  nlinarith

theorem fin3_split : ∀ k m j mp mq : Fin 3, m ≠ k → j ≠ k → m ≠ j → mp ≠ k → mq ≠ k → mp ≠ mq →
    (mp = m ∧ mq = j) ∨ (mp = j ∧ mq = m) := by decide

theorem supp_orient (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V)
    {X : Plane} (hXV : X ≠ V) (m : Fin 3) (hs : Supp D X V x.1 m)
    (hend : (D.tile x.1).pts (m + 1) = V ∨ (D.tile x.1).pts (m + 2) = V) (hv : ∃ k, (D.tile x.1).pts k = V) (σ : Bool)
    (hside : OnSide D σ X V x.1 m) :
    (σ = true → Par (F.q x) (toV2 (X - V))) ∧ (σ = false → Par (F.p x) (toV2 (X - V))) := by
  obtain ⟨k, mp, mq, hk, hmp, hmq, hpq, hp, hq, -, -⟩ := tile_sector_edges F x hv
  have hinj := (D.tile x.1).indep.injective
  have hok := crs_nonneg_of_secOK (F.hok x)
  have n1 : m + 2 ≠ m + 1 := (by decide : ∀ m : Fin 3, m + 2 ≠ m + 1) m
  have n2 : m + 1 ≠ m + 2 := (by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m
  have m1 : m ≠ m + 1 := (by decide : ∀ m : Fin 3, m ≠ m + 1) m
  have m2 : m ≠ m + 2 := (by decide : ∀ m : Fin 3, m ≠ m + 2) m
  -- j = index of V on the edge, j' = other endpoint
  obtain ⟨j, j', hj, hj', hjm, hjm', hW⟩ : ∃ j j' : Fin 3, (D.tile x.1).pts j = V ∧ j' ≠ j ∧ j ≠ m ∧ j' ≠ m ∧
      (D.tile x.1).pts j' ∈ segment ℝ X V := by
    rcases hend with he | he
    · exact ⟨m + 1, m + 2, he, n1, m1.symm, m2.symm, hs.2⟩
    · exact ⟨m + 2, m + 1, he, n2, m2.symm, m1.symm, hs.1⟩
  have hjk : j = k := hinj (hj.trans hk.symm)
  subst hjk
  have hmk : m ≠ j := hjm.symm
  have hWV : (D.tile x.1).pts j' ≠ V := fun h => hj' (hinj (h.trans hj.symm))
  have hpar := par_of_mem_segment hXV hW hWV
  have hcr := crX_eq X V ((D.tile x.1).pts m)
  have hside' : (σ = true → 0 < crX X V ((D.tile x.1).pts m)) ∧ (σ = false → crX X V ((D.tile x.1).pts m) < 0) := by
    constructor <;> intro h <;> subst h <;> simpa [OnSide] using hside
  rcases fin3_split j m j' mp mq hmk hj' hjm'.symm hmp hmq hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpZ : F.p x = toV2 ((D.tile x.1).pts m - V) := by rw [← hp, h1]
    have hqW : F.q x = toV2 ((D.tile x.1).pts j' - V) := by rw [← hq, h2]
    have hqd : Par (F.q x) (toV2 (X - V)) := by rw [hqW]; exact hpar
    have hA := sign_A (zs := F.p x) hqd hok
    rw [hpZ] at hA
    refine ⟨fun _ => hqd, fun hσ => ?_⟩
    have := hside'.2 hσ
    rw [hcr] at this
    linarith
  · have hpW : F.p x = toV2 ((D.tile x.1).pts j' - V) := by rw [← hp, h1]
    have hqZ : F.q x = toV2 ((D.tile x.1).pts m - V) := by rw [← hq, h2]
    have hpd : Par (F.p x) (toV2 (X - V)) := by rw [hpW]; exact hpar
    have hB := sign_B (zs := F.q x) hpd hok
    rw [hqZ] at hB
    refine ⟨fun hσ => ?_, fun _ => hpd⟩
    have := hside'.1 hσ
    rw [hcr] at this
    linarith

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.wd_opposite
#print axioms Erdos634.Draft.BeesonL71.opposite_of_par
#print axioms Erdos634.Draft.BeesonL71.supp_orient
