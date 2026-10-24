import Erdos634.Draft.BeesonFan8Full
import Erdos634.Draft.BeesonFan6SideA

/-!
# FAN9 step 1: the side-length bridge (side length = sum of the tile-edge lengths on it)

NOTE, UNAUDITED.  Credit: Beeson-Rosu (2607.23453v3, Lemmas 31, 35, 36 and Theorem 37 use "X = pa + qb + rc"), Beeson 1206.2229,
Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`side_counts`: on side `k` of a real `CongruentDissection` with `a < b < c` (`a = d12`, `b = d02`, `c = d01` of the model), the
`n` tile edges on the side are listed injectively and exhaustively as `E`; each has length `a`, `b` or `c`; and the side length is
`p a + q b + r c` with `p, q, r` the numbers of edges of those lengths.  Also `2 <= r` as soon as two distinct `c` edges are on the side,
`1 <= q` as soon as a `b` edge is.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.TilePlacement Erdos634.Placement
  Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.BeesonFan3 Erdos634.BeesonFan6 Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonFan9

variable {N : ℕ}

/-- the length of the tile edge `(i, j)` -/
noncomputable def elen (D : CongruentDissection N) (e : Fin N × Fin 3) : ℝ :=
  dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))

/-- the tile edge `(i, j)` lies on side `k` of the target -/
def OnSide (D : CongruentDissection N) (k : Fin 3) (e : Fin N × Fin 3) : Prop :=
  wallFun D.target k ((D.tile e.1).pts e.2) = 0 ∧ wallFun D.target k ((D.tile e.1).pts (e.2 + 1)) = 0

theorem elen_cases (D : CongruentDissection N) (e : Fin N × Fin 3) :
    elen D e = dist (D.model.pts 1) (D.model.pts 2) ∨ elen D e = dist (D.model.pts 0) (D.model.pts 2) ∨
      elen D e = dist (D.model.pts 0) (D.model.pts 1) := by
  obtain ⟨σ, -, hd⟩ := tile_sigma D e.1
  have hne : e.2 ≠ e.2 + 1 := by
    have : ∀ j : Fin 3, j ≠ j + 1 := by decide
    exact this e.2
  have h := hd (σ.symm e.2) (σ.symm (e.2 + 1))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  have hu : σ.symm e.2 ≠ σ.symm (e.2 + 1) := fun h' => hne (σ.symm.injective h')
  unfold elen
  rw [← h]
  generalize σ.symm e.2 = u at hu ⊢
  generalize σ.symm (e.2 + 1) = v at hu ⊢
  have dc : ∀ x y : Fin 3, dist (D.model.pts x) (D.model.pts y) = dist (D.model.pts y) (D.model.pts x) := fun x y => dist_comm _ _
  fin_cases u <;> fin_cases v <;> first | exact (hu rfl).elim | exact Or.inl (by first | rfl | exact dc _ _) | exact Or.inr (Or.inl (by first | rfl | exact dc _ _)) | exact Or.inr (Or.inr (by first | rfl | exact dc _ _))

theorem side_counts (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ (n : ℕ) (E : Fin n → Fin N × Fin 3) (p q r : ℕ), Function.Injective E ∧ (∀ t, OnSide D k (E t)) ∧
      (∀ e, OnSide D k e → ∃ t, E t = e) ∧
      dist (D.target.pts k) (D.target.pts (k + 1)) =
        p * dist (D.model.pts 1) (D.model.pts 2) + q * dist (D.model.pts 0) (D.model.pts 2) +
          r * dist (D.model.pts 0) (D.model.pts 1) ∧
      (∀ e e', e ≠ e' → OnSide D k e → OnSide D k e' → elen D e = dist (D.model.pts 0) (D.model.pts 1) →
        elen D e' = dist (D.model.pts 0) (D.model.pts 1) → 2 ≤ r) ∧
      (∀ e, OnSide D k e → elen D e = dist (D.model.pts 0) (D.model.pts 1) → 1 ≤ r) ∧
      (∀ e, OnSide D k e → elen D e = dist (D.model.pts 0) (D.model.pts 2) → 1 ≤ q) ∧
      (q = 0 → ∀ e, OnSide D k e → elen D e ≠ dist (D.model.pts 0) (D.model.pts 2)) := by
  classical
  obtain ⟨n, E, P, hn0, hp0, hpn, hWE, hends, hτ, hsurj, hint, ⟨d, hd, hker⟩, hthird⟩ := side_chain_data hN D k
  set a := dist (D.model.pts 1) (D.model.pts 2) with ha
  set b := dist (D.model.pts 0) (D.model.pts 2) with hb
  set c := dist (D.model.pts 0) (D.model.pts 1) with hc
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
  -- partition by length
  have hcls : ∀ t : Fin n, elen D (E t) = a ∨ elen D (E t) = b ∨ elen D (E t) = c := fun t => elen_cases D (E t)
  have hsurj' : ∀ e, OnSide D k e → ∃ t, E t = e := fun e h => hsurj e.1 e.2 h.1 h.2
  have hboole : ∀ (P : Fin n → Prop) [DecidablePred P] (x : ℝ),
      ∑ t : Fin n, (if P t then x else 0) = (Finset.univ.filter P).card * x := by
    intro P _ x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hab' : a ≠ b := hab.ne
  have hbc' : b ≠ c := hbc.ne
  have hac' : a ≠ c := (hab.trans hbc).ne
  have hdecomp : ∀ t : Fin n, elen D (E t) =
      (if elen D (E t) = a then a else 0) + (if elen D (E t) = b then b else 0) + (if elen D (E t) = c then c else 0) := by
    intro t
    rcases hcls t with h | h | h
    · simp [h, hab', hac']
    · simp [h, hab'.symm, hbc']
    · simp [h, hac'.symm, hbc'.symm]
  have hcard_of : ∀ (v : ℝ) (e : Fin N × Fin 3), OnSide D k e → elen D e = v →
      0 < (Finset.univ.filter fun t : Fin n => elen D (E t) = v).card := by
    intro v e he hev
    obtain ⟨t, ht⟩ := hsurj' e he
    exact Finset.card_pos.mpr ⟨t, by simp [ht, hev]⟩
  refine ⟨n, E, (Finset.univ.filter fun t : Fin n => elen D (E t) = a).card,
    (Finset.univ.filter fun t : Fin n => elen D (E t) = b).card,
    (Finset.univ.filter fun t : Fin n => elen D (E t) = c).card, hEinj, fun t => hWE t, hsurj', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum, Finset.sum_congr rfl (fun t _ => hdecomp t), Finset.sum_add_distrib, Finset.sum_add_distrib,
      hboole, hboole, hboole]
  · intro e e' hne he he' h1 h2
    obtain ⟨t, rfl⟩ := hsurj' e he
    obtain ⟨t', rfl⟩ := hsurj' e' he'
    have htt : t ≠ t' := fun h => hne (by rw [h])
    exact Finset.one_lt_card.mpr ⟨t, by simp [h1], t', by simp [h2], htt⟩
  · intro e he h1; exact hcard_of c e he h1
  · intro e he h1; exact hcard_of b e he h1
  · intro hq e he h1
    have := hcard_of b e he h1
    omega

#print axioms Erdos634.Draft.BeesonFan9.side_counts

end Erdos634.Draft.BeesonFan9
