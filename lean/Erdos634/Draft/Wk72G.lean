import Erdos634.Draft.Wk72F

/-!
# Wk72G: half-plane tests, convexity, closedness, `SimTrap` and area of a piece (generic over `Alg`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (Thm 2); the family `C(n,k)` is OURS (`internal notes`).
For a piece `p` with `ev lam > 0`:
* `side_le` / `side_ge`: if `r - ⟨m, corner_k⟩` (resp. `⟨m, corner_k⟩ - r`) passes the sound sign test `A.nonneg` at the four exact corners, the piece lies in the closed half-plane `⟪m, z⟫ ≤ ev r / 4` (resp. `≥`).
* `Pset_simtrap`, `Pset_convex`, `Pset_closed`, `volume_Pset = ofReal (λ² sin α (x + cos α))`.
-/

namespace Erdos634.Draft.Wk72

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

variable {A : Alg} {α : ℝ}

theorem Pset_params (C : Ctx A α) (p : PDg A) (hl : 0 < A.ev p.lam) :
    0 ≤ cMod α ∧ 0 < tScale C p ∧ 0 < tScale C p * 1 ∧
    0 < tScale C p * bMod α (A.ev C.xE) - 2 * (tScale C p * 1) * cMod α := by
  have hs := C.sin_pos
  have hc := C.cos_pos
  have hx := C.x_pos
  have ht : 0 < tScale C p := by unfold tScale; positivity
  refine ⟨by unfold cMod; positivity, ht, by linarith, ?_⟩
  have : tScale C p * bMod α (A.ev C.xE) - 2 * (tScale C p * 1) * cMod α = A.ev p.lam * A.ev C.xE := by
    unfold tScale bMod cMod
    field_simp
    ring
  rw [this]; positivity

theorem Pset_simtrap (C : Ctx A α) {p : PDg A} (hl : 0 < A.ev p.lam) :
    SimTrap (cMod α) (bMod α (A.ev C.xE)) 1 (Pset C p) :=
  ⟨pO p, uR α p.d, vR α p.d, tScale C p, (Pset_params C p hl).2.1, uR_norm α p.d, vR_norm α p.d, uv_orth α p.d, rfl⟩

theorem Pset_convex (C : Ctx A α) (p : PDg A) : Convex ℝ (Pset C p) :=
  frImg_convex (uR_norm α p.d) (vR_norm α p.d) (uv_orth α p.d) (trapCoords_convex _ _ _)

theorem Pset_closed (C : Ctx A α) {p : PDg A} (hl : 0 < A.ev p.lam) : IsClosed (Pset C p) := by
  obtain ⟨h1, h2, h3, h4⟩ := Pset_params C p hl
  exact frImg_closed _ _ _ (trapCoords_compact h1 h3.le)

theorem side_le (C : Ctx A α) {p : PDg A} (hl : 0 < A.ev p.lam) (m : A.S × A.S) (r : A.S)
    (hm : ∀ k : Fin 4, A.nonneg (A.sub r (dotA A m (vtx C p k))) = true) :
    Pset C p ⊆ {z | ⟪pt (A.ev m.1) (A.ev m.2), z⟫ ≤ A.ev r / 4} := by
  obtain ⟨h1, h2, h3, h4⟩ := Pset_params C p hl
  obtain ⟨c0, c1, c2, c3⟩ := corner_inner C p m
  have g : ∀ k : Fin 4, A.ev (dotA A m (vtx C p k)) / 4 ≤ A.ev r / 4 := by
    intro k
    have := A.nonneg_sound (hm k)
    rw [A.ev_sub] at this
    linarith
  refine frImg_trap_subset h1 h3 h4 ?_ ?_ ?_ ?_
  · rw [c0]; exact g 0
  · rw [c1]; exact g 1
  · rw [c2]; exact g 2
  · rw [c3]; exact g 3

theorem side_ge (C : Ctx A α) {p : PDg A} (hl : 0 < A.ev p.lam) (m : A.S × A.S) (r : A.S)
    (hm : ∀ k : Fin 4, A.nonneg (A.sub (dotA A m (vtx C p k)) r) = true) :
    Pset C p ⊆ {z | A.ev r / 4 ≤ ⟪pt (A.ev m.1) (A.ev m.2), z⟫} := by
  obtain ⟨h1, h2, h3, h4⟩ := Pset_params C p hl
  obtain ⟨c0, c1, c2, c3⟩ := corner_inner C p m
  have g : ∀ k : Fin 4, A.ev r / 4 ≤ A.ev (dotA A m (vtx C p k)) / 4 := by
    intro k
    have := A.nonneg_sound (hm k)
    rw [A.ev_sub] at this
    linarith
  refine frImg_trap_subset_ge h1 h3 h4 ?_ ?_ ?_ ?_
  · rw [c0]; exact g 0
  · rw [c1]; exact g 1
  · rw [c2]; exact g 2
  · rw [c3]; exact g 3

theorem volume_Pset (C : Ctx A α) {p : PDg A} (hl : 0 < A.ev p.lam) :
    volume (Pset C p) = ENNReal.ofReal (A.ev p.lam ^ 2 * Real.sin α * (A.ev C.xE + Real.cos α)) := by
  obtain ⟨h1, h2, h3, h4⟩ := Pset_params C p hl
  have hs := C.sin_pos
  have e := volume_frImg_trap (O := pO p) (u := uR α p.d) (v := vR α p.d) (uR_norm α p.d) (vR_norm α p.d) (uv_orth α p.d)
    h1 h3.le h4.le
  unfold Pset
  rw [e]
  congr 1
  unfold tScale bMod cMod
  field_simp
  ring

/-- the exact separation test for a pair: the outward normal of edge `k` of `p`, nonzero, with `p` on one side and `q` on the other (closed). -/
def edgeNormal (C : Ctx A α) (p : PDg A) (k : Fin 4) : A.S × A.S :=
  (A.sub (vtx C p (k + 1)).2 (vtx C p k).2, A.neg (A.sub (vtx C p (k + 1)).1 (vtx C p k).1))

def edgeR (C : Ctx A α) (p : PDg A) (k : Fin 4) : A.S := dotA A (edgeNormal C p k) (vtx C p k)

def sepOne (C : Ctx A α) (p q : PDg A) (k : Fin 4) : Bool :=
  A.nonneg (A.sub (A.add (A.mul (edgeNormal C p k).1 (edgeNormal C p k).1) (A.mul (edgeNormal C p k).2 (edgeNormal C p k).2)) A.one) &&
  (List.finRange 4).all (fun l => A.nonneg (A.sub (edgeR C p k) (dotA A (edgeNormal C p k) (vtx C p l)))) &&
  (List.finRange 4).all (fun l => A.nonneg (A.sub (dotA A (edgeNormal C p k) (vtx C q l)) (edgeR C p k)))

def sepOK (C : Ctx A α) (p q : PDg A) (e : ℕ) : Bool :=
  if e < 4 then sepOne C p q ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩ else sepOne C q p ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩

theorem sepOne_sound (C : Ctx A α) {p q : PDg A} (hp : 0 < A.ev p.lam) (hq : 0 < A.ev q.lam) {k : Fin 4}
    (h : sepOne C p q k = true) : Disjoint (interior (Pset C p)) (interior (Pset C q)) := by
  unfold sepOne at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hn := A.nonneg_sound h0
  simp only [A.ev_sub, A.ev_add, A.ev_mul, A.ev_one] at hn
  have hS := side_le C hp (edgeNormal C p k) (edgeR C p k) h1
  have hT := side_ge C hq (edgeNormal C p k) (edgeR C p k) h2
  have hm : (pt (A.ev (edgeNormal C p k).1) (A.ev (edgeNormal C p k).2) : Plane) ≠ 0 := by
    intro hz
    have a := congrArg (fun w : Plane => w 0) hz
    have b := congrArg (fun w : Plane => w 1) hz
    simp only [pt_zero, pt_one] at a b
    simp only [PiLp.zero_apply] at a b
    rw [a, b] at hn
    norm_num at hn
  exact disjoint_interior_of_halfplanes hm hS hT

theorem sepOK_sound (C : Ctx A α) {p q : PDg A} (hp : 0 < A.ev p.lam) (hq : 0 < A.ev q.lam) {e : ℕ}
    (h : sepOK C p q e = true) : Disjoint (interior (Pset C p)) (interior (Pset C q)) := by
  unfold sepOK at h
  split_ifs at h with hc
  · exact sepOne_sound C hp hq h
  · exact (sepOne_sound C hq hp h).symm

end Erdos634.Draft.Wk72
