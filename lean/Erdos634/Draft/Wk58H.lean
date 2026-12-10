import Erdos634.Draft.Wk58G

/-!
# Wk58H: triangle pieces in rotated frames of one model; the region of a lattice triangle is the triangle (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: the triangles `E V_{i-1} V_i` are images of one another under the spiral similarity, ratio rational).

* `pq_inj`, `mem_triReg_pq`: skew coordinates are unique; `pq V u w p q` lies in `triReg` iff `p, q >= 0, p + q <= n`.
* `triReg_eq_tri`: if `b = a + n u`, `c = a + n w` (`cross2 u w > 0`, `n >= 1`) then `(triOf a b c).carrier = triReg u w a n`.
* `ld_tri_rot`: the model `M0 = (a, a + u0, a + w0)` and ANY rotated frame `(rot u0, rot w0)` (any `c^2 + s^2 = 1`) at any base point `V`: `ld_tri` applies (Gram data are rotation invariant);
  in particular the point-reflected frame `(-u0, -w0)` and the spiral frames `Rot(i d) (u0, w0)`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

theorem pq_inj {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) {p q p' q' : ℝ} (h : pq V u w p q = pq V u w p' q') :
    p = p' ∧ q = q' := by
  have h1 : pq V u w p q - pq V u w p' q' = 0 := sub_eq_zero.mpr h
  rw [pq_sub] at h1
  have c1 : cross2 ((p - p') • u + (q - q') • w) w = (p - p') * cross2 u w := by
    have : (p - p') • u + (q - q') • w = (p - p') • u + (q - q') • w := rfl
    have e : w = (0 : ℝ) • u + (1 : ℝ) • w := by module
    have := cross_pq u w (p - p') (q - q') 0 1
    rw [← e] at this
    rw [this]; ring
  have c2 : cross2 u ((p - p') • u + (q - q') • w) = (q - q') * cross2 u w := by
    have e : u = (1 : ℝ) • u + (0 : ℝ) • w := by module
    have := cross_pq u w 1 0 (p - p') (q - q')
    rw [← e] at this
    rw [this]; ring
  rw [h1] at c1 c2
  have z1 : cross2 (0 : Plane) w = 0 := by simp [cross2]
  have z2 : cross2 u (0 : Plane) = 0 := by simp [cross2]
  rw [z1] at c1
  rw [z2] at c2
  constructor
  · have := mul_eq_zero.mp c1.symm
    rcases this with h | h
    · linarith
    · exact absurd h hK.ne'
  · have := mul_eq_zero.mp c2.symm
    rcases this with h | h
    · linarith
    · exact absurd h hK.ne'

theorem mem_triReg_pq {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (n : ℕ) (p q : ℝ) :
    pq V u w p q ∈ triReg u w V n ↔ 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ n := by
  constructor
  · rintro ⟨p', q', h, h1, h2, h3⟩
    obtain ⟨e1, e2⟩ := pq_inj hK V h
    subst e1 e2
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p, q, rfl, h1, h2, h3⟩

theorem triReg_eq_tri {u w : Plane} (hK : 0 < cross2 u w) (a b c : Plane) (n : ℕ) (hn : 1 ≤ n)
    (hb : b = a + (n : ℝ) • u) (hc : c = a + (n : ℝ) • w) (h : 0 < cross2 (b - a) (c - a)) :
    (triOf a b c h).carrier = triReg u w a n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  ext y
  obtain ⟨p, q, rfl⟩ := exists_pq hK a y
  rw [triOf_carrier, mem_triReg_pq hK]
  have e1 : b - a = (n : ℝ) • u + (0 : ℝ) • w := by rw [hb]; module
  have e2 : c - b = (-(n : ℝ)) • u + (n : ℝ) • w := by rw [hb, hc]; module
  have e3 : a - c = (0 : ℝ) • u + (-(n : ℝ)) • w := by rw [hc]; module
  have f1 : pq a u w p q - a = p • u + q • w := by unfold pq; module
  have f2 : pq a u w p q - b = (p - n) • u + q • w := by rw [hb]; unfold pq; module
  have f3 : pq a u w p q - c = p • u + (q - n) • w := by rw [hc]; unfold pq; module
  rw [e1, e2, e3, f1, f2, f3, cross_pq, cross_pq, cross_pq]
  have key : ∀ X : ℝ, 0 ≤ X * cross2 u w ↔ 0 ≤ X := fun X => mul_nonneg_iff_of_pos_right hK
  simp only [key]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith

/-- rotation of a vector by the angle with cosine `c` and sine `s`. -/
noncomputable def rot (c s : ℝ) (v : Plane) : Plane := mkPt (c * v 0 - s * v 1) (s * v 0 + c * v 1)

theorem rot_sub (c s : ℝ) (v v' : Plane) : rot c s v - rot c s v' = rot c s (v - v') := by
  ext j; fin_cases j <;> simp [rot, mkPt_zero, mkPt_one] <;> ring

theorem cross2_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (v v' : Plane) : cross2 (rot c s v) (rot c s v') = cross2 v v' := by
  unfold cross2 rot
  simp only [mkPt_zero, mkPt_one]
  linear_combination (v 0 * v' 1 - v 1 * v' 0) * hcs

theorem norm_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (v : Plane) : ‖rot c s v‖ = ‖v‖ := by
  have h : ‖rot c s v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_plane, norm_sq_plane]
    unfold rot
    simp only [mkPt_zero, mkPt_one]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hcs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem ld_tri_rot (a u0 w0 : Plane) (hK0 : 0 < cross2 u0 w0) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (V : Plane) (n : ℕ) (hn : 1 ≤ n) :
    LD (triOf a (a + u0) (a + w0) (by simpa [cross2] using hK0))
      (triReg (rot c s u0) (rot c s w0) V n)
      (fun X => (if V = X then 1 else 0) - (if V + (n : ℝ) • rot c s u0 = X then 1 else 0)) := by
  have hK : 0 < cross2 (rot c s u0) (rot c s w0) := by rw [cross2_rot hcs]; exact hK0
  refine ld_tri hK V _ ?_ ?_ ?_ n hn
  · show ‖rot c s u0‖ = dist a (a + u0)
    rw [dist_eq_norm, norm_rot hcs]
    simp
  · show ‖rot c s w0‖ = dist a (a + w0)
    rw [dist_eq_norm, norm_rot hcs]
    simp
  · show ‖rot c s u0 - rot c s w0‖ = dist (a + u0) (a + w0)
    rw [dist_eq_norm, rot_sub, norm_rot hcs]
    congr 1; abel

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.triReg_eq_tri
#print axioms Erdos634.Draft.Wk58.ld_tri_rot
