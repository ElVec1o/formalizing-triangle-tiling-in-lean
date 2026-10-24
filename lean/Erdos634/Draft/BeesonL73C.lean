import Erdos634.Draft.BeesonFan9Bridge

/-!
# Beeson 1206.1974 v7, Lemma 7.5: `side_edges_sum` (a side of the target = sum of the lengths of the tile edges on it; general tile, no `a < b < c`)

NOTE, UNAUDITED.  Credit: Beeson-Rosu (2607.23453 v3), Michael Beeson (1206.1974 v7), Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

The first half of `BeesonFan9.side_counts` (`side_chain_data` + telescoping along the wall), without the three-way counting that uses `a < b < c`.
`E` lists the edges on the side injectively and exhaustively, and `dist (target.pts k) (target.pts (k+1)) = sum_t elen D (E t)`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.TilePlacement Erdos634.Placement
  Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.BeesonFan3 Erdos634.BeesonFan6 Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonL73

variable {N : ℕ}

open Erdos634.Draft.BeesonFan9

theorem side_edges_sum (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) :
    ∃ (n : ℕ) (E : Fin n → Fin N × Fin 3), Function.Injective E ∧ (∀ t, OnSide D k (E t)) ∧
      (∀ e, OnSide D k e → ∃ t, E t = e) ∧
      dist (D.target.pts k) (D.target.pts (k + 1)) = ∑ t : Fin n, elen D (E t) := by
  classical
  obtain ⟨n, E, P, hn0, hp0, hpn, hWE, hends, hτ, hsurj, hint, ⟨d, hd, hker⟩, hthird⟩ := side_chain_data hN D k
  have hEinj : Function.Injective E := fun t t' h => hτ t t' (by rw [h])
  -- all chain points on the wall
  have hpw : ∀ q : Fin (n + 1), wallFun D.target k (P q) = 0 := by
    intro q
    by_cases hq : q.val < n
    · have := hends ⟨q.val, hq⟩
      rcases this with ⟨h1, -⟩ | ⟨-, h1⟩
      · have e : (⟨q.val, hq⟩ : Fin n).castSucc = q := Fin.ext rfl
        rw [e] at h1; rw [← h1]; exact (hWE _).1
      · have e : (⟨q.val, hq⟩ : Fin n).castSucc = q := Fin.ext rfl
        rw [e] at h1; rw [← h1]; exact (hWE _).2
    · have hqn : q = Fin.last n := Fin.ext (by have := q.isLt; simp; omega)
      rw [hqn, hpn]
      have hk : k + 2 ≠ k + 1 := by
        have : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
        exact this k
      rw [wallFun_pts, if_neg hk]
  -- edge length equals chain gap
  have hlen : ∀ t : Fin n, elen D (E t) = dist (P t.castSucc) (P t.succ) := by
    intro t
    unfold elen
    rcases hends t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  -- telescoping
  let f : ℕ → ℝ := fun t => if h : t < n then dist (P ⟨t, by omega⟩) (P ⟨t + 1, by omega⟩) else 0
  let PP : ℕ → Plane := fun m => P ⟨min m n, by omega⟩
  have htel : ∀ m, m ≤ n → dist (PP 0) (PP m) = ∑ t ∈ Finset.range m, f t := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < n := hm
      rw [Finset.sum_range_succ, ← ih hm'.le]
      have hPm : PP m = P ⟨m, by omega⟩ := by simp only [PP]; congr 1; exact Fin.ext (by simp; omega)
      have hPm1 : PP (m + 1) = P ⟨m + 1, by omega⟩ := by simp only [PP]; congr 1; exact Fin.ext (by simp; omega)
      have hfm : f m = dist (PP m) (PP (m + 1)) := by simp only [f]; rw [dif_pos hm', hPm, hPm1]
      rw [hfm]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp
      · have hP0 : PP 0 = P 0 := by simp only [PP]; congr 1
        have hs : Sbtw ℝ (PP 0) (PP m) (PP (m + 1)) := by
          rw [hP0, hPm, hPm1]
          exact sbtw_of_line (wallFun D.target k) d hker (hpw _) (hpw _) (hpw _)
            (hd (by show (0 : Fin (n+1)) < ⟨m, _⟩; exact Fin.mk_lt_mk.mpr h0 |> fun h => by simpa using h))
            (hd (by show (⟨m, _⟩ : Fin (n+1)) < ⟨m + 1, _⟩; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
        exact (hs.wbtw.dist_add_dist).symm
  have hsum : dist (D.target.pts k) (D.target.pts (k + 1)) = ∑ t : Fin n, elen D (E t) := by
    have h1 := htel n le_rfl
    have hP0 : PP 0 = D.target.pts k := by rw [← hp0]; simp only [PP]; congr 1
    have hPn : PP n = D.target.pts (k + 1) := by
      rw [← hpn]; simp only [PP]; congr 1; exact Fin.ext (by simp)
    rw [hP0, hPn] at h1
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun t => f t) n]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hlen t]; simp only [f]; rw [dif_pos t.isLt]; rfl
  exact ⟨n, E, hEinj, fun t => hWE t, fun e h => hsurj e.1 e.2 h.1 h.2, hsum⟩

end Erdos634.Draft.BeesonL73

#print axioms Erdos634.Draft.BeesonL73.side_edges_sum
