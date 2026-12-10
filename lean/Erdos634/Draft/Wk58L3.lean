import Erdos634.Draft.Wk58L2

/-!
# Wk58L3: `cover_A` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, Fig. 1); see `Wk58L`, `Wk58L2`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem cover_A (A : Set Plane) (hAc : Convex ℝ A) (S : Plane) (hψA : ∀ y ∈ A, S - y ∈ A)
    (hZA : ∀ j ≤ k, F.Z j ∈ A) (hEA : F.E ∈ A) (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (xa xc : Plane) (hK : 0 < cross2 xa xc)
    (hP : F.Z k = F.Z 0 + (p : ℝ) • xa) (hS : S = F.Z 0 + F.Z k + (m : ℝ) • xc)
    (hside : ∀ x ∈ A, ∀ i < k, 0 ≤ cross2 (F.Z (i + 1) - F.Z i) (x - F.Z i))
    (hedge1 : ∀ x ∈ A, 0 ≤ cross2 xc (x - F.Z k)) (hedge2 : ∀ x ∈ A, 0 ≤ cross2 (-xc) (x - (S - F.Z k))) :
    A = ((⋃ j ∈ Finset.range k, (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier) ∪ rectReg xa xc (F.Z 0) p m) ∪
      (⋃ j ∈ Finset.range k, (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier) := by
  classical
  have hcx := F.cx_neg hp hK hP
  have hC := F.C0_eq S m xc hS
  have e1 : S - F.Z k = F.Z 0 + (m : ℝ) • xc := by rw [hS]; abel
  have e2 : S - F.Z 0 = F.Z k + (m : ℝ) • xc := by rw [hS]; abel
  have hZ0 : F.Z 0 ∈ A := hZA 0 (by omega)
  have hZk : F.Z k ∈ A := hZA k le_rfl
  ext x
  constructor
  · intro hx
    by_cases hg : 0 ≤ gF F.E F.q F.d F.x F.y 0 x
    · left; left
      obtain ⟨i, hi, hxi⟩ := sector F.E F.hq F.hd0 F.hd1 F.hz F.hkd x hg (fun i hi => hside x hx i hi)
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨i, hi, hxi⟩
    · push Not at hg
      by_cases hc : (m : ℝ) * (F.x * xc 1 - F.y * xc 0) ≤ gF F.E F.q F.d F.x F.y 0 x
      · left; right
        obtain ⟨s, t, hxst⟩ := exists_pq hK (F.Z 0) x
        subst hxst
        have hg' := F.gF0_par (xc := xc) hp hP s t
        rw [hg'] at hg hc
        have ht0 : 0 ≤ t := by nlinarith
        have htm : t ≤ m := by nlinarith
        have h1 := hedge1 _ hx
        have h2 := hedge2 _ hx
        have v1 : pq (F.Z 0) xa xc s t - F.Z k = (s - p) • xa + t • xc := by rw [hP]; unfold pq; module
        have v2 : pq (F.Z 0) xa xc s t - (S - F.Z k) = s • xa + (t - m) • xc := by rw [e1]; unfold pq; module
        have c1 : cross2 xc ((s - p) • xa + t • xc) = (p - s) * cross2 xa xc := by
          have := cross_pq xa xc 0 1 (s - p) t
          simp only [zero_smul, one_smul, zero_add] at this
          rw [this]; ring
        have c2 : cross2 (-xc) (s • xa + (t - m) • xc) = s * cross2 xa xc := by
          have := cross_pq xa xc 0 (-1) s (t - m)
          simp only [zero_smul, neg_smul, one_smul, zero_add] at this
          rw [this]; ring
        rw [v1, c1] at h1
        rw [v2, c2] at h2
        have hs1 : s ≤ p := by nlinarith
        have hs0 : 0 ≤ s := by nlinarith
        exact ⟨s, t, rfl, hs0, hs1, ht0, htm⟩
      · push Not at hc
        right
        have hy := hψA x hx
        have hgy : 0 ≤ gF F.E F.q F.d F.x F.y 0 (S - x) := by
          rw [F.gF0_psi, hC]; linarith
        obtain ⟨i, hi, hxi⟩ := sector F.E F.hq F.hd0 F.hd1 F.hz F.hkd (S - x) hgy
          (fun i hi => hside (S - x) hy i hi)
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨i, hi, S - x, hxi, by show S - (S - x) = x; abel⟩
  · rintro ((hx | hx) | hx)
    · simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx
      obtain ⟨j, hj, hxj⟩ := hx
      exact F.fan_sub_A A hAc hZA hEA hj hxj
    · exact F.par_sub_A A hAc S p m hp hm xa xc hP hS hZ0 hZk (hψA _ hZk) (hψA _ hZ0) hx
    · simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx
      obtain ⟨j, hj, y, hy, rfl⟩ := hx
      exact hψA y (F.fan_sub_A A hAc hZA hEA hj hy)

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.FanData.cover_A
