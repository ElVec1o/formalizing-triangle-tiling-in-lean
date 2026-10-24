import Erdos634.Draft.BeesonL84C
import Erdos634.Draft.BeesonL71O
import Erdos634.Draft.BeesonL71L
import Erdos634.Draft.BeesonL71I

/-!
# Beeson 1206.2229 v4, Lemmas 15/16 (case `3 alpha + 2 beta = pi`): angle arithmetic and the spoke pattern at a vertex (chunk A)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 15; model: 1206.1974 v7 Lemma 7.1 via `BeesonL71K`, `BeesonRF18C`), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Setting: a `CongruentDissection D`, an index `kA` with `mA D kA = alpha` (the model side `a = dist (pts (kA+1)) (pts (kA+2))` is opposite `alpha`), and
`3 alpha + 2 beta = pi` where `beta = mA D (kA+1)` or `mA D (kA+2)`, `alpha/pi` irrational.
* `type_count`: `i alpha + j beta + k gamma = pi` (naturals) forces `(i,j,k) in {(3,2,0),(1,1,1)}` in the form `j + k = 2`, `i + 2 k = 3`.
* `angles_inj`: the three model angles are pairwise distinct; `sides_ne`: hence the sides `b, c` differ from `a`.
* `even_nonA`: in a half-fan (angle sum `pi`) the number of tiles with angle `beta` or `gamma` is even (it is 2).
* `vertex_pattern_a`: a tile with its `alpha` at `V` has no spoke of length `a`; any other tile has exactly one.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71 Erdos634.Draft.BeesonL71

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

theorem type_count (α β : ℝ) (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (i j k : ℕ)
    (h : (i : ℝ) * α + j * β + k * (Real.pi - α - β) = Real.pi) : j + k = 2 ∧ i + 2 * k = 3 := by
  have hpi := Real.pi_pos
  have hb : β = (Real.pi - 3 * α) / 2 := by linarith
  have hγ : Real.pi - α - β = 2 * α + β := by linarith
  rw [hγ] at h
  rw [hb] at h
  have key : (2 * ((i : ℝ) + 2 * k) - 3 * ((j : ℝ) + k)) * α = (2 - ((j : ℝ) + k)) * Real.pi := by
    linear_combination 2 * h
  by_cases hz : 2 * ((i : ℝ) + 2 * k) - 3 * ((j : ℝ) + k) = 0
  · rw [hz, zero_mul] at key
    have h2 : 2 - ((j : ℝ) + k) = 0 := by
      rcases mul_eq_zero.mp key.symm with h | h
      · exact h
      · exact absurd h hpi.ne'
    have hjk : (j : ℝ) + k = 2 := by linarith
    have hik : (i : ℝ) + 2 * k = 3 := by rw [hjk] at hz; linarith
    exact ⟨by exact_mod_cast hjk, by exact_mod_cast hik⟩
  · exfalso
    apply hirr
    refine ⟨((2 : ℚ) - j - k) / (2 * ((i : ℚ) + 2 * k) - 3 * ((j : ℚ) + k)), ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hz]
    linear_combination key

theorem angles_distinct (D : CongruentDissection N) (kA : Fin 3)
    (hrel : 3 * mA D kA + 2 * mA D (kA + 1) = Real.pi ∨ 3 * mA D kA + 2 * mA D (kA + 2) = Real.pi)
    (hirr : ¬ ∃ q : ℚ, mA D kA = (q : ℝ) * Real.pi) :
    mA D kA ≠ mA D (kA + 1) ∧ mA D kA ≠ mA D (kA + 2) ∧ mA D (kA + 1) ≠ mA D (kA + 2) := by
  have hrot := mA_rot D kA
  have p0 := mA_pos D kA
  have p1 := mA_pos D (kA + 1)
  have p2 := mA_pos D (kA + 2)
  have h5 : ∀ x : ℝ, 3 * mA D kA + 2 * x = Real.pi → x = mA D kA → False := by
    intro x hx hxa
    apply hirr
    exact ⟨1 / 5, by rw [hxa] at hx; push_cast; linarith⟩
  rcases hrel with h | h
  · refine ⟨fun e => h5 _ h e.symm, ?_, ?_⟩ <;> intro e <;> linarith
  · refine ⟨?_, fun e => h5 _ h e.symm, ?_⟩ <;> intro e <;> linarith

theorem angles_inj (D : CongruentDissection N) (kA : Fin 3)
    (hrel : 3 * mA D kA + 2 * mA D (kA + 1) = Real.pi ∨ 3 * mA D kA + 2 * mA D (kA + 2) = Real.pi)
    (hirr : ¬ ∃ q : ℚ, mA D kA = (q : ℝ) * Real.pi) : ∀ i j : Fin 3, mA D i = mA D j → i = j := by
  obtain ⟨d1, d2, d3⟩ := angles_distinct D kA hrel hirr
  have hk3 : ∀ k : Fin 3, k = kA ∨ k = kA + 1 ∨ k = kA + 2 :=
    fun k => (by decide : ∀ k kA : Fin 3, k = kA ∨ k = kA + 1 ∨ k = kA + 2) k kA
  intro i j h
  rcases hk3 i with rfl | rfl | rfl <;> rcases hk3 j with rfl | rfl | rfl
  · rfl
  · exact absurd h d1
  · exact absurd h d2
  · exact absurd h.symm d1
  · rfl
  · exact absurd h d3
  · exact absurd h.symm d2
  · exact absurd h.symm d3
  · rfl

theorem even_nonA (D : CongruentDissection N) (kA : Fin 3)
    (hrel : 3 * mA D kA + 2 * mA D (kA + 1) = Real.pi ∨ 3 * mA D kA + 2 * mA D (kA + 2) = Real.pi)
    (hirr : ¬ ∃ q : ℚ, mA D kA = (q : ℝ) * Real.pi) (x y z : ℕ)
    (h : (x : ℝ) * mA D (kA + 1) + y * mA D (kA + 2) + z * mA D kA = Real.pi) : Even (x + y) := by
  have hrot := mA_rot D kA
  rcases hrel with hr | hr
  · have hγ : mA D (kA + 2) = Real.pi - mA D kA - mA D (kA + 1) := by linarith
    rw [hγ] at h
    have := type_count (mA D kA) (mA D (kA + 1)) hr hirr z x y (by linarith)
    exact ⟨1, by omega⟩
  · have hγ : mA D (kA + 1) = Real.pi - mA D kA - mA D (kA + 2) := by linarith
    rw [hγ] at h
    have := type_count (mA D kA) (mA D (kA + 2)) hr hirr z y x (by linarith)
    exact ⟨1, by omega⟩

theorem sides_ne (D : CongruentDissection N) (kA : Fin 3) (hinj : ∀ i j : Fin 3, mA D i = mA D j → i = j) :
    dist (D.model.pts kA) (D.model.pts (kA + 1)) ≠ dist (D.model.pts (kA + 1)) (D.model.pts (kA + 2)) ∧
    dist (D.model.pts kA) (D.model.pts (kA + 2)) ≠ dist (D.model.pts (kA + 1)) (D.model.pts (kA + 2)) := by
  have f1 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  have f2 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have f3 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have f4 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
  constructor
  · intro h
    have hiso := EuclideanGeometry.angle_eq_angle_of_dist_eq
      (p₁ := D.model.pts (kA + 1)) (p₂ := D.model.pts (kA + 2)) (p₃ := D.model.pts kA)
      (by rw [dist_comm (D.model.pts (kA + 1)) (D.model.pts kA)]; exact h.symm)
    have e1 : mA D kA = EuclideanGeometry.angle (D.model.pts (kA + 1)) (D.model.pts kA) (D.model.pts (kA + 2)) := rfl
    have e2 : mA D (kA + 2) = EuclideanGeometry.angle (D.model.pts kA) (D.model.pts (kA + 2)) (D.model.pts (kA + 1)) := by
      show EuclideanGeometry.angle (D.model.pts (kA + 2 + 1)) (D.model.pts (kA + 2)) (D.model.pts (kA + 2 + 2)) = _
      rw [f3, f4]
    have : mA D kA = mA D (kA + 2) := by
      rw [e1, e2, ← hiso, EuclideanGeometry.angle_comm]
    exact (by decide : ∀ k : Fin 3, k ≠ k + 2) kA (hinj _ _ this)
  · intro h
    have hiso := EuclideanGeometry.angle_eq_angle_of_dist_eq
      (p₁ := D.model.pts (kA + 2)) (p₂ := D.model.pts (kA + 1)) (p₃ := D.model.pts kA)
      (by rw [dist_comm (D.model.pts (kA + 2)) (D.model.pts (kA + 1)), dist_comm (D.model.pts (kA + 2)) (D.model.pts kA)]
          exact h.symm)
    have e1 : mA D kA = EuclideanGeometry.angle (D.model.pts (kA + 1)) (D.model.pts kA) (D.model.pts (kA + 2)) := rfl
    have e2 : mA D (kA + 1) = EuclideanGeometry.angle (D.model.pts (kA + 2)) (D.model.pts (kA + 1)) (D.model.pts kA) := by
      show EuclideanGeometry.angle (D.model.pts (kA + 1 + 1)) (D.model.pts (kA + 1)) (D.model.pts (kA + 1 + 2)) = _
      rw [f1, f2]
    have : mA D kA = mA D (kA + 1) := by
      rw [e1, e2, hiso, EuclideanGeometry.angle_comm]
    exact (by decide : ∀ k : Fin 3, k ≠ k + 1) kA (hinj _ _ this)

theorem sq_ne_of_ne' {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (h : d ≠ c) : d ^ 2 ≠ c ^ 2 := by
  intro h2
  apply h
  nlinarith [sq_nonneg (d - c), sq_nonneg (d + c)]

theorem vertex_pattern_a (D : CongruentDissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (x : AtV D.toDissection V) (hv : ∃ k, (D.tile x.1).pts k = V) (kA : Fin 3)
    (hinj : ∀ i j : Fin 3, mA D i = mA D j → i = j)
    (g : Fin 3) (hang : (D.tile x.1).localAngle V = mA D g) {a : ℝ}
    (ha : a = dist (D.model.pts (kA + 1)) (D.model.pts (kA + 2)))
    (hne1 : dist (D.model.pts kA) (D.model.pts (kA + 1)) ≠ a)
    (hne2 : dist (D.model.pts kA) (D.model.pts (kA + 2)) ≠ a) :
    (g = kA → nsq (F.p x) ≠ a ^ 2 ∧ nsq (F.q x) ≠ a ^ 2) ∧
    (g ≠ kA → (nsq (F.p x) = a ^ 2 ∧ nsq (F.q x) ≠ a ^ 2) ∨ (nsq (F.q x) = a ^ 2 ∧ nsq (F.p x) ≠ a ^ 2)) := by
  have ha0 : 0 ≤ a := by rw [ha]; exact dist_nonneg
  have hk3 : ∀ k : Fin 3, k = kA ∨ k = kA + 1 ∨ k = kA + 2 :=
    fun k => (by decide : ∀ k kA : Fin 3, k = kA ∨ k = kA + 1 ∨ k = kA + 2) k kA
  obtain ⟨k, mp, mq, hk, hmp, hmq, hpq, -, -, hnp, hnq⟩ := tile_sector_edges F x hv
  obtain ⟨m, hmang, hve⟩ := vertex_edges_gen D x.1 k
  have hangm : mA D m = mA D g := by rw [← hmang, hk, hang]
  have hmg : m = g := hinj _ _ hangm
  subst hmg
  have hne : ∀ d : ℝ, 0 ≤ d → d ≠ a → d ^ 2 ≠ a ^ 2 := fun d hd h => sq_ne_of_ne' hd ha0 h
  have e1 : dist ((D.tile x.1).pts (k + 1)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 1)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have e2 : dist ((D.tile x.1).pts (k + 2)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 2)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have hmq' : (mp = k + 1 ∧ mq = k + 2) ∨ (mp = k + 2 ∧ mq = k + 1) := fin3_pair _ _ _ hmp hmq hpq
  have P : (m = kA → dist (D.model.pts m) (D.model.pts (m + 1)) ≠ a ∧ dist (D.model.pts m) (D.model.pts (m + 2)) ≠ a) ∧
      (m ≠ kA → (dist (D.model.pts m) (D.model.pts (m + 1)) = a ∧ dist (D.model.pts m) (D.model.pts (m + 2)) ≠ a) ∨
        (dist (D.model.pts m) (D.model.pts (m + 2)) = a ∧ dist (D.model.pts m) (D.model.pts (m + 1)) ≠ a)) := by
    have f1 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
    have f2 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
    have f3 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
    have f4 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; exact ⟨hne1, hne2⟩
    · rcases hk3 m with hm | hm | hm
      · exact absurd hm h
      · rw [hm, f1, f2]
        left
        refine ⟨ha.symm, ?_⟩
        rw [dist_comm]; exact hne1
      · rw [hm, f3, f4]
        right
        refine ⟨?_, ?_⟩
        · rw [ha, dist_comm]
        · rw [dist_comm]; exact hne2
  rw [hnp, hnq]
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · obtain ⟨hP1, hP2⟩ := P.1 hg
    rcases hmq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e1, e2] <;> rcases hve with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> exact ⟨hne _ dist_nonneg (by assumption), hne _ dist_nonneg (by assumption)⟩
  · have hP := P.2 hg
    have key : ∀ d1 d2 : ℝ, 0 ≤ d1 → 0 ≤ d2 → ((d1 = a ∧ d2 ≠ a) ∨ (d2 = a ∧ d1 ≠ a)) →
        (d1 ^ 2 = a ^ 2 ∧ d2 ^ 2 ≠ a ^ 2) ∨ (d2 ^ 2 = a ^ 2 ∧ d1 ^ 2 ≠ a ^ 2) := by
      intro d1 d2 h1 h2 h
      rcases h with ⟨u, v⟩ | ⟨u, v⟩
      · left; exact ⟨by rw [u], hne _ h2 v⟩
      · right; exact ⟨by rw [u], hne _ h1 v⟩
    have hP' : (dist (D.model.pts m) (D.model.pts (m + 2)) = a ∧ dist (D.model.pts m) (D.model.pts (m + 1)) ≠ a) ∨
        (dist (D.model.pts m) (D.model.pts (m + 1)) = a ∧ dist (D.model.pts m) (D.model.pts (m + 2)) ≠ a) := hP.symm
    rcases hmq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e1, e2] <;> rcases hve with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact key _ _ dist_nonneg dist_nonneg hP
    · exact key _ _ dist_nonneg dist_nonneg hP'
    · exact key _ _ dist_nonneg dist_nonneg hP'
    · exact key _ _ dist_nonneg dist_nonneg hP

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.type_count
#print axioms Erdos634.Draft.BeesonRF20.angles_inj
#print axioms Erdos634.Draft.BeesonRF20.even_nonA
#print axioms Erdos634.Draft.BeesonRF20.sides_ne
#print axioms Erdos634.Draft.BeesonRF20.vertex_pattern_a
