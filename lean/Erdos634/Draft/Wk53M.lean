import Erdos634.Draft.Wk53L

/-!
# Wk53M: helper lemmas for the vertex deletion step (DCG 19 Lemma 8): injectivity, edges inside edge sets, the single trapezoid, the side point `X`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
* `inj_of_ccw`: a counterclockwise `SimpleLoop` has injective vertices (`n >= 4`: `inj_simple`; `n = 3`: `ne_succ`).
* `side_sub_edge`: the side `[v_{n-1}, v_0]` lies in `edgeSetP P.v`; `edge_sub_ext`: every edge `[extV k, extV (k+1)]` of the extended loop lies in its edge set.
* `trapDec_single`: an `IsSymTrap` is `TrapDec .. 1`.  `X_mem_side`: `X = (a, 0)` lies on `[Pr, V]` for `0 < a < D`.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk52 (nx fin_val_succ inj_simple)
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk38 (TrapDec IsSymTrap)

theorem inj_of_ccw {n : ℕ} [NeZero n] (P : SimpleLoop n) (hs : 0 < shoe P.v) : Function.Injective P.v := by
  have h3 := P.three_le
  rcases (by omega : n = 3 ∨ 4 ≤ n) with h | h
  · subst h
    intro a b hab
    have n0 := ne_succ P hs 0
    have n1 := ne_succ P hs 1
    have n2 := ne_succ P hs 2
    have e1 : (0 : Fin 3) + 1 = 1 := rfl
    have e2 : (1 : Fin 3) + 1 = 2 := rfl
    have e3 : (2 : Fin 3) + 1 = 0 := rfl
    rw [e1] at n0; rw [e2] at n1; rw [e3] at n2
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
  · exact inj_simple P h

theorem side_sub_edge {n : ℕ} [NeZero n] (P : SimpleLoop n) (hn3 : 3 ≤ n) :
    segment ℝ (vNP P (n - 1)) (vNP P 0) ⊆ edgeSetP P.v := by
  intro z hz
  unfold edgeSetP
  refine Set.mem_iUnion.mpr ⟨((n - 1 : ℕ) : Fin n), ?_⟩
  have e : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), Fin.natCast_self]
  rw [e]
  exact hz

theorem edge_sub_ext {n : ℕ} [NeZero n] (P : SimpleLoop n) (X Z Y : Plane) {k : ℕ} (hk : k < n + 3) :
    segment ℝ (extV P X Z Y k) (extV P X Z Y (nx (n + 3) k)) ⊆ edgeSetP (fun j : Fin (n + 3) => extV P X Z Y j.val) := by
  intro z hz
  have e : (((⟨k, hk⟩ : Fin (n + 3)) + 1).val) = nx (n + 3) k := fin_val_succ (by omega) ⟨k, hk⟩
  have hmem : z ∈ segment ℝ ((fun j : Fin (n + 3) => extV P X Z Y j.val) ⟨k, hk⟩)
      ((fun j : Fin (n + 3) => extV P X Z Y j.val) (⟨k, hk⟩ + 1)) := by
    simp only [e]
    exact hz
  unfold edgeSetP
  exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hmem⟩

theorem trapDec_single {γ δ : ℝ} {S : Set Plane} (h : IsSymTrap γ δ S) : TrapDec γ δ S 1 := by
  refine ⟨{S}, by simp, ?_, by simp, ?_⟩
  · intro T hT
    rw [Finset.mem_singleton] at hT
    rw [hT]; exact h
  · intro T hT T' hT' hne
    rw [Finset.mem_singleton] at hT hT'
    exact absurd (hT.trans hT'.symm) hne

theorem X_mem_side {u : Plane} (V : Plane) {a D : ℝ} (ha : 0 < a) (haD : a < D) :
    fpt V u a 0 ∈ segment ℝ (fpt V u D 0) (fpt V u 0 0) := by
  have hD : 0 < D := lt_trans ha haD
  have := fpt_mem_seg (u := u) V D 0 0 0 ((D - a) / D) (by apply div_nonneg <;> linarith) (by rw [div_le_one hD]; linarith)
  convert this using 2 <;> field_simp <;> ring

end Erdos634.Draft.Wk53
