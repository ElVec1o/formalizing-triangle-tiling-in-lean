import Mathlib
import Erdos634.Draft.Wk70E
import Erdos634.Draft.LaczFormalL37Plane

/-!
# Wk71A: the labelled chart toolkit, `CLD` and the labelled rational similar tile (item 15e, atom G2a)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334-335: "It is easy to check that the tiling obtained this way is regular"; Discrete Math. 140 (1995) Lemmas 2.1, 2.2),
Beeson, Beeson-Zhang, Zhang; `Wk58.LD`, `Wk70.ld_simtri` (this project).

* `Mq R q`: the model `(1/q) R.Delta` with the labels `1, 2` exchanged, so that the model labels `(0, 1, 2)` are the angles `(alpha, beta, gamma) = (theta0, theta2, theta1)` of `R.Delta` and
  `LD (Mq R q)` counts `#alpha - #beta`.
* `CLD R S d`: for all multiples `q` of a base denominator `q0`, `S` is an `LD (Mq R q)` with the defect `d` (the defect does not depend on `q`).  `CLD.union`, `CLD.congr_d`, `CLD.congr_R`.
* `cld_tile`: a triangle `T` with `dist (T i) (T j) = k * dist (R.Delta (sigma i)) (R.Delta (sigma j))`, `k` rational positive, is a `CLD` with the defect
  `[T (sigma^-1 0) = X] - [T (sigma^-1 2) = X]` (the corner carrying the angle theta0 minus the corner carrying theta2).
Witness `cld_tile_witness` (the model itself, `k = 1`); control `cld_tile_k_zero` (`k = 0` is impossible).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58 Erdos634.LaczL22 Erdos634.Realizable

namespace Erdos634.Draft.Wk71

/-- the model `(1/q) R.Delta`, labels `1, 2` exchanged -/
noncomputable def Mq (R : RTri) (q : ℕ+) : Tri :=
  (scaleTri (1 / ((q : ℕ) : ℝ)) (one_div_ne_zero (Nat.cast_ne_zero.mpr q.ne_zero)) R.Δ).relabel (Equiv.swap 1 2)

theorem Mq_dist (R : RTri) (q : ℕ+) (i j : Fin 3) :
    dist ((Mq R q).pts i) ((Mq R q).pts j) =
      (1 / ((q : ℕ) : ℝ)) * dist (R.Δ.pts (Equiv.swap (1 : Fin 3) 2 i)) (R.Δ.pts (Equiv.swap (1 : Fin 3) 2 j)) := by
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.mpr q.pos
  simp only [Mq, Tri.relabel_pts, scaleTri_pts]
  rw [dist_homothety, abs_of_pos (by positivity)]

/-- the indicator of a point -/
noncomputable def ind (p X : Plane) : ℤ := open Classical in if p = X then 1 else 0

/-- the defect `[p = X] - [q = X]` -/
noncomputable def dd (p q : Plane) : Plane → ℤ := fun X => ind p X - ind q X

/-- labelled dissection for all multiples of a base denominator, with a defect independent of the denominator -/
def CLD (R : RTri) (S : Set Plane) (d : Plane → ℤ) : Prop :=
  ∃ q0 : ℕ+, ∀ q : ℕ+, q0 ∣ q → LD (Mq R q) S d

theorem CLD.congr_d {R : RTri} {S : Set Plane} {d d' : Plane → ℤ} (h : CLD R S d) (hd : ∀ X, d X = d' X) : CLD R S d' := by
  obtain ⟨q0, h⟩ := h
  exact ⟨q0, fun q hq => LD.congr_d (h q hq) hd⟩

theorem CLD.congr_R {R : RTri} {S S' : Set Plane} {d : Plane → ℤ} (h : CLD R S d) (hS : S = S') : CLD R S' d := by
  subst hS; exact h

theorem CLD.union {R : RTri} {S1 S2 : Set Plane} {d1 d2 : Plane → ℤ} (h1 : CLD R S1 d1) (h2 : CLD R S2 d2)
    (hd : Disjoint (interior S1) (interior S2)) : CLD R (S1 ∪ S2) (fun X => d1 X + d2 X) := by
  obtain ⟨q1, h1⟩ := h1
  obtain ⟨q2, h2⟩ := h2
  refine ⟨q1 * q2, fun q hq => LD.union (h1 q ((Dvd.intro _ rfl).trans hq)) (h2 q ((Dvd.intro_left _ rfl).trans hq)) hd⟩

theorem CLD.empty (R : RTri) : CLD R ∅ (fun _ => 0) := ⟨1, fun q _ => LD.empty _⟩

/-- the labelled model dissects itself, for a trivial reason: a witness that `CLD` is nonvacuous -/
theorem exists_nat_scale (x : ℚ) (hx : 0 < x) (m : ℕ) (hm : x.den ∣ m) (hm0 : 0 < m) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℚ) = x * m := by
  obtain ⟨c, hc⟩ := hm
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h] at hc; omega
    · exact h
  have hnt : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg hnum.le
  have hnt0 : 0 < x.num.toNat := by omega
  refine ⟨x.num.toNat * c, by nlinarith, ?_⟩
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have hx' : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
  have hntq : (x.num.toNat : ℚ) = (x.num : ℚ) := by exact_mod_cast hnt
  rw [hc]
  push_cast
  rw [hntq, ← hx']
  ring

/-- **the labelled rational similar tile** (a `CLD` for a triangle `k`-similar to `R.Delta` through the vertex correspondence `sigma`) -/
theorem cld_tile (R : RTri) (T : Tri) (σ : Equiv.Perm (Fin 3)) (k : ℚ) (hk : 0 < k)
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = (k : ℝ) * dist (R.Δ.pts (σ i)) (R.Δ.pts (σ j))) :
    CLD R T.carrier (dd (T.pts (σ.symm 0)) (T.pts (σ.symm 2))) := by
  refine ⟨⟨k.den, k.den_pos⟩, fun q hq => ?_⟩
  have hqd : k.den ∣ (q : ℕ) := PNat.dvd_iff.mp hq
  obtain ⟨n, hn1, hn⟩ := exists_nat_scale k hk (q : ℕ) hqd q.pos
  have hnR : (n : ℝ) = (k : ℝ) * ((q : ℕ) : ℝ) := by exact_mod_cast hn
  have hqR : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.mpr q.pos
  set s : Equiv.Perm (Fin 3) := Equiv.swap 1 2 with hs
  have ss : ∀ x, s (s x) = x := fun x => Equiv.swap_apply_self 1 2 x
  have hd' : ∀ i j, dist (T.pts i) (T.pts j) = (n : ℝ) *
      dist ((Mq R q).pts ((σ.trans s) i)) ((Mq R q).pts ((σ.trans s) j)) := by
    intro i j
    rw [Mq_dist]
    simp only [Equiv.trans_apply, ← hs, ss]
    rw [hd i j, hnR]
    field_simp
  have key := Erdos634.Draft.Wk70.ld_simtri (Mq R q) T (σ.trans s) n hn1 hd'
  refine LD.congr_d key (fun X => ?_)
  have s0 : s 0 = 0 := by rw [hs]; decide
  have s1 : s 1 = 2 := by rw [hs]; decide
  have hsy : s.symm = s := by rw [hs, Equiv.symm_swap]
  have e0 : (σ.trans s).symm 0 = σ.symm 0 := by simp only [Equiv.symm_trans_apply, hsy, s0]
  have e1 : (σ.trans s).symm 1 = σ.symm 2 := by simp only [Equiv.symm_trans_apply, hsy, s1]
  rw [e0, e1]
  rfl

/-- witness: the model `R.Delta` itself (`sigma = 1`, `k = 1`) is a `CLD` -/
theorem cld_tile_witness (R : RTri) : CLD R R.Δ.carrier (dd (R.Δ.pts 0) (R.Δ.pts 2)) := by
  have := cld_tile R R.Δ 1 1 one_pos (by intro i j; simp)
  simpa using this

/-- control: `k = 0` is impossible for a nondegenerate triangle -/
theorem cld_tile_k_zero (R : RTri) (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    ¬ ∀ i j, dist (T.pts i) (T.pts j) = ((0 : ℚ) : ℝ) * dist (R.Δ.pts (σ i)) (R.Δ.pts (σ j)) := by
  intro h
  have h01 := h 0 1
  simp at h01
  exact absurd (T.indep.injective h01) (by decide)

#print axioms Erdos634.Draft.Wk71.cld_tile
#print axioms Erdos634.Draft.Wk71.CLD.union
#print axioms Erdos634.Draft.Wk71.cld_tile_witness

end Erdos634.Draft.Wk71
