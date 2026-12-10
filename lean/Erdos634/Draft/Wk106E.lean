import Erdos634.Draft.Wk106D

/-!
# Wk106E: how two edges of a `Gamma_a` cycle can meet

For a directed cycle of Laczkovich's graph `Gamma_a` (DCG 48 (2012), Sect. 4; structure `Cyc`, which records that each edge
turns to the side of the previous `a`-run): `n >= 3`; an edge through the head of another is parallel to it; edges meeting in
inner points are parallel; and two parallel edges which meet point in opposite directions with their runs on opposite sides of
the line (`Cyc.parallel_meet`).  `gamma` is not used.

All graph notions are Laczkovich's.  Formalization debt only.  NOTE, UNAUDITED.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
  Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal.Graph (V2 crs dt nsq neg2 Par SecOK inInt inCone toV2 TriStep NotComb RunEnd pt_ext)
open Complex Filter Topology

namespace Erdos634.Draft.LaczFormal.Wk106

variable {N n : ℕ} [NeZero n]

theorem walkT_cons_tail {D : RegionDissection N} {d : V2} {X Y : Plane} {e : Fin N × Plane × Plane}
    {L : List (Fin N × Plane × Plane)} (W : RG.WalkT D d X Y (e :: L)) : RG.WalkT D d e.2.2 Y L := by
  cases W with
  | cons _ w => exact w

theorem walkR_cons_tail {D : RegionDissection N} {d : V2} {X Y : Plane} {e : Fin N × Plane × Plane}
    {L : List (Fin N × Plane × Plane)} (W : RG.WalkR D d X Y (e :: L)) : RG.WalkR D d e.2.2 Y L := by
  cases W with
  | cons _ w => exact w

/-- A directed cycle of `Gamma_a`, with chosen edge data. -/
structure Cyc (D : CongruentRegionDissection N) (n : ℕ) [NeZero n] where
  V : Fin n → Plane
  inj : Function.Injective V
  E : ∀ i : Fin n, EdgeD D (V i) (V (i + 1))
  turn : ∀ i : Fin n, 0 < (E i).sg * crs (E i).d (E (i + 1)).d

variable {D : CongruentRegionDissection N} (C : Cyc D n)

/-- The step vector of the edge `i`. -/
theorem Cyc.step (i : Fin n) : ∃ T : ℝ, 0 < T ∧ toV2 (C.V (i + 1) - C.V i) = (T * (C.E i).d.1, T * (C.E i).d.2) := by
  obtain ⟨T, TY, hT, -, hH, -⟩ := edge_walks (C.E i)
  exact ⟨T, hT, hH⟩

theorem Cyc.three (C : Cyc D n) : 3 ≤ n := by
  have h1 : n ≠ 1 := by
    intro h
    obtain ⟨T, hT, hs⟩ := C.step 0
    have : (0 : Fin n) + 1 = 0 := by
      have : Subsingleton (Fin n) := by rw [h]; infer_instance
      exact Subsingleton.elim _ _
    have hV : C.V (0 + 1) = C.V 0 := congrArg C.V this
    have a := congrArg Prod.fst hs
    have b := congrArg Prod.snd hs
    simp only [toV2, PiLp.sub_apply, hV, sub_self] at a b
    exact (C.E 0).hd (Prod.ext ((mul_eq_zero.mp a.symm).resolve_left hT.ne') ((mul_eq_zero.mp b.symm).resolve_left hT.ne'))
  have h2 : n ≠ 2 := by
    intro h
    obtain ⟨T, hT, hs⟩ := C.step 0
    obtain ⟨T', hT', hs'⟩ := C.step (0 + 1)
    have e2 : (0 : Fin n) + 1 + 1 = 0 := by
      apply Fin.ext
      have h1 : (1 : ℕ) % n = 1 := Nat.mod_eq_of_lt (by omega)
      simp [Fin.val_add, h1, h]
    have hV : C.V (0 + 1 + 1) = C.V 0 := congrArg C.V e2
    have a := congrArg Prod.fst hs
    have b := congrArg Prod.snd hs
    have a' := congrArg Prod.fst hs'
    have b' := congrArg Prod.snd hs'
    simp only [toV2, PiLp.sub_apply, hV] at a b a' b'
    have ex : T' * (C.E (0 + 1)).d.1 = -(T * (C.E 0).d.1) := by linear_combination -a - a'
    have ey : T' * (C.E (0 + 1)).d.2 = -(T * (C.E 0).d.2) := by linear_combination -b - b'
    have hz : crs (C.E 0).d (C.E (0 + 1)).d = 0 := by
      have : T' * crs (C.E 0).d (C.E (0 + 1)).d = 0 := by
        unfold crs; linear_combination (C.E 0).d.1 * ey - (C.E 0).d.2 * ex
      exact (mul_eq_zero.mp this).resolve_left hT'.ne'
    have := C.turn 0
    rw [hz, mul_zero] at this
    exact lt_irrefl _ this
  have h0 : n ≠ 0 := NeZero.ne n
  omega

/-- The segment of the edge `i`. -/
def Cyc.seg (i : Fin n) : Set Plane := segment ℝ (C.V i) (C.V (i + 1))

theorem Cyc.mem_seg {i : Fin n} {Q : Plane} (h : Q ∈ C.seg i) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Q = C.V i + t • (C.V (i + 1) - C.V i) := by
  unfold Cyc.seg at h
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨a, b⟩, e⟩ := h
  exact ⟨t, a, b, e.symm⟩

section

variable {idx : Fin N → Equiv.Perm (Fin 3)}
  (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
  (hnc : NotComb (slen D 0) (slen D 1) (slen D 2))
include hidx hnc

/-- At the head of the edge `i` a tile has the head inside one of its sides along the edge. -/
theorem Cyc.straight (i : Fin n) : ∃ s b A B, ∃ σ : ℝ, Side D s (C.E i).d b A B ∧ 0 < σ ∧ σ < 1 ∧
    C.V (i + 1) = A + σ • (B - A) := by
  obtain ⟨s, b, A, B, σ, h1, h2, h3, h4⟩ := edge_inner hidx hnc (C.E i) (τ := 1) one_pos le_rfl
  refine ⟨s, b, A, B, σ, h1, h2, h3, ?_⟩
  rw [← h4]; module

/-- An edge which passes through the head of the edge `i` is parallel to the edge `i`. -/
theorem Cyc.par_at_head (i k : Fin n) {t : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (h : C.V (i + 1) = C.V k + t • (C.V (k + 1) - C.V k)) : crs (C.E i).d (C.E k).d = 0 := by
  obtain ⟨s, b, A, B, σ, hS, s0, s1, hQ⟩ := C.straight hidx hnc i
  have := through hS s0 s1 hQ (C.E k) t0 t1 h
  obtain ⟨T, hT, hs⟩ := C.step k
  rw [hs] at this
  have e : crs (C.E i).d (T * (C.E k).d.1, T * (C.E k).d.2) = T * crs (C.E i).d (C.E k).d := by unfold crs; ring
  rw [e] at this
  exact (mul_eq_zero.mp this).resolve_left hT.ne'

/-- Two edges which meet in inner points of both are parallel. -/
theorem Cyc.par_inner (j k : Fin n) {s t : ℝ} (s0 : 0 < s) (s1 : s < 1) (t0 : 0 < t) (t1 : t < 1)
    (h : C.V j + s • (C.V (j + 1) - C.V j) = C.V k + t • (C.V (k + 1) - C.V k)) : crs (C.E j).d (C.E k).d = 0 := by
  obtain ⟨i, b, A, B, σ, hS, a0, a1, hQ⟩ := edge_inner hidx hnc (C.E j) s0 s1.le
  have := through hS a0 a1 hQ (C.E k) t0 t1 h
  obtain ⟨T, hT, hs⟩ := C.step k
  rw [hs] at this
  have e : crs (C.E j).d (T * (C.E k).d.1, T * (C.E k).d.2) = T * crs (C.E j).d (C.E k).d := by unfold crs; ring
  rw [e] at this
  exact (mul_eq_zero.mp this).resolve_left hT.ne'

set_option maxHeartbeats 3200000 in
/-- **Two parallel edges which meet** point in opposite directions and carry their runs on opposite sides of the line. -/
theorem Cyc.parallel_meet (j k : Fin n) (hjk : j ≠ k) (hpar : crs (C.E j).d (C.E k).d = 0)
    {Q : Plane} (hQj : Q ∈ C.seg j) (hQk : Q ∈ C.seg k) :
    (∃ c : ℝ, 0 < c ∧ (C.E k).d = (-(c * (C.E j).d.1), -(c * (C.E j).d.2))) ∧ (C.E k).left = (C.E j).left := by
  set dj := (C.E j).d with hdj
  set dk := (C.E k).d with hdk
  have hdj0 : dj ≠ 0 := (C.E j).hd
  have hdk0 : dk ≠ 0 := (C.E k).hd
  have hnsq : 0 < dj.1 ^ 2 + dj.2 ^ 2 := by
    have : dj.1 ≠ 0 ∨ dj.2 ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hdj0 (Prod.ext hh.1 hh.2)
    rcases this with h | h <;> positivity
  set lam : ℝ := (dj.1 * dk.1 + dj.2 * dk.2) / (dj.1 ^ 2 + dj.2 ^ 2) with hlam
  have hk1 : dk.1 = lam * dj.1 := by
    rw [hlam, div_mul_eq_mul_div, eq_div_iff hnsq.ne']
    unfold crs at hpar; linear_combination (-dj.2) * hpar
  have hk2 : dk.2 = lam * dj.2 := by
    rw [hlam, div_mul_eq_mul_div, eq_div_iff hnsq.ne']
    unfold crs at hpar; linear_combination (dj.1) * hpar
  have hlam0 : lam ≠ 0 := by
    intro h
    exact hdk0 (Prod.ext (by rw [hk1, h, zero_mul]; rfl) (by rw [hk2, h, zero_mul]; rfl))
  obtain ⟨Tj, TYj, hTj, hTYj, hHj, hYj⟩ := edge_walks (C.E j)
  obtain ⟨Tk, TYk, hTk, hTYk, hHk, hYk⟩ := edge_walks (C.E k)
  rw [← hdj] at hHj
  rw [← hdk] at hHk
  obtain ⟨sj, sj0, sj1, eQj⟩ := C.mem_seg hQj
  obtain ⟨sk, sk0, sk1, eQk⟩ := C.mem_seg hQk
  have aj1 := congrArg Prod.fst hHj
  have aj2 := congrArg Prod.snd hHj
  have ak1 := congrArg Prod.fst hHk
  have ak2 := congrArg Prod.snd hHk
  simp only [toV2, PiLp.sub_apply] at aj1 aj2 ak1 ak2
  -- coordinate of the start of `k` along `dj`
  set t : ℝ := sj * Tj - sk * Tk * lam with ht
  have hX' : toV2 (C.V k - C.V j) = (t * dj.1, t * dj.2) := by
    have h := eQj.symm.trans eQk
    have h1 := congrArg (fun p : Plane => p 0) h
    have h2 := congrArg (fun p : Plane => p 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1 h2
    rw [aj1, ak1, hk1] at h1
    rw [aj2, ak2, hk2] at h2
    unfold toV2
    ext <;> simp only [PiLp.sub_apply]
    · rw [ht]; linear_combination -h1
    · rw [ht]; linear_combination -h2
  rcases lt_or_gt_of_ne hlam0 with hneg | hpos
  swap
  · -- same direction: impossible
    exfalso
    have hdir : (C.E k).d = (lam * (C.E j).d.1, lam * (C.E j).d.2) := by
      rw [← hdk, ← hdj]; exact Prod.ext hk1 hk2
    rcases lt_trichotomy t 0 with h | h | h
    · -- the start of `j` lies inside `k`
      have hdir' : (C.E j).d = (lam⁻¹ * (C.E k).d.1, lam⁻¹ * (C.E k).d.2) := by
        rw [← hdk, ← hdj]
        exact Prod.ext (by rw [hk1, ← mul_assoc, inv_mul_cancel₀ hlam0, one_mul])
          (by rw [hk2, ← mul_assoc, inv_mul_cancel₀ hlam0, one_mul])
      have hX : toV2 (C.V j - C.V k) = ((-t / lam) * (C.E k).d.1, (-t / lam) * (C.E k).d.2) := by
        have a := congrArg Prod.fst hX'
        have b := congrArg Prod.snd hX'
        simp only [toV2, PiLp.sub_apply] at a b
        rw [← hdk]
        unfold toV2
        ext <;> simp only [PiLp.sub_apply]
        · rw [hk1]; field_simp; linear_combination -a
        · rw [hk2]; field_simp; linear_combination -b
      refine no_same_direction (C.E k) (C.E j) (inv_pos.2 hpos) hdir' hTk (hdk ▸ hHk) hX (div_pos (neg_pos.2 h) hpos) ?_
      rw [div_le_iff₀ hpos]
      have : -t = sk * Tk * lam - sj * Tj := by rw [ht]; ring
      rw [this]
      have a : sk * (Tk * lam) ≤ 1 * (Tk * lam) := mul_le_mul_of_nonneg_right sk1 (mul_nonneg hTk.le hpos.le)
      have b : 0 ≤ sj * Tj := mul_nonneg sj0 hTj.le
      nlinarith
    · rw [h, zero_mul, zero_mul] at hX'
      have a := congrArg Prod.fst hX'
      have b := congrArg Prod.snd hX'
      simp only [toV2, PiLp.sub_apply] at a b
      apply hjk
      apply C.inj
      apply pt_ext
      · linarith
      · linarith
    · refine no_same_direction (C.E j) (C.E k) hpos hdir hTj (hdj ▸ hHj) (hdj ▸ hX') h ?_
      have a : sj * Tj ≤ 1 * Tj := mul_le_mul_of_nonneg_right sj1 hTj.le
      have b : 0 ≤ sk * Tk * lam := mul_nonneg (mul_nonneg sk0 hTk.le) hpos.le
      rw [ht]; linarith
  -- opposite directions
  set c : ℝ := -lam with hc
  have hc0 : 0 < c := neg_pos.2 hneg
  have hdir : (C.E k).d = (-(c * (C.E j).d.1), -(c * (C.E j).d.2)) := by
    rw [← hdk, ← hdj, hc]
    exact Prod.ext (by rw [hk1]; ring) (by rw [hk2]; ring)
  refine ⟨⟨c, hc0, hdir⟩, ?_⟩
  have htval : t = sj * Tj + sk * Tk * c := by rw [ht, hc]; ring
  have ht0 : 0 ≤ t := by
    rw [htval]
    exact add_nonneg (mul_nonneg sj0 hTj.le) (mul_nonneg (mul_nonneg sk0 hTk.le) hc0.le)
  have B1 : c * TYk ≤ t :=
    antiparallel_behind (C.E j) (C.E k) hc0 hdir hTj (hdj ▸ hHj) (hdj ▸ hX') ht0 (hdk ▸ hYk)
  have hdir' : (C.E j).d = (-(c⁻¹ * (C.E k).d.1), -(c⁻¹ * (C.E k).d.2)) := by
    rw [← hdk, ← hdj]
    refine Prod.ext ?_ ?_
    · show dj.1 = -(c⁻¹ * dk.1)
      rw [hk1, hc]; field_simp
    · show dj.2 = -(c⁻¹ * dk.2)
      rw [hk2, hc]; field_simp
  have hXj : toV2 (C.V j - C.V k) = ((t / c) * (C.E k).d.1, (t / c) * (C.E k).d.2) := by
    have a := congrArg Prod.fst hX'
    have b := congrArg Prod.snd hX'
    simp only [toV2, PiLp.sub_apply] at a b
    rw [← hdk]
    unfold toV2
    ext <;> simp only [PiLp.sub_apply]
    · rw [hk1, show lam = -c by rw [hc]; ring]; field_simp; linear_combination -a
    · rw [hk2, show lam = -c by rw [hc]; ring]; field_simp; linear_combination -b
  have B2 : c⁻¹ * TYj ≤ t / c :=
    antiparallel_behind (C.E k) (C.E j) (inv_pos.2 hc0) hdir' hTk (hdk ▸ hHk) hXj (div_nonneg ht0 hc0.le)
      (hdj ▸ hYj)
  have B2' : TYj ≤ t := by
    have := mul_le_mul_of_nonneg_left B2 hc0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul, mul_div_cancel₀ t hc0.ne'] at this
  have hcT : c * Tk < t := lt_of_lt_of_le (mul_lt_mul_of_pos_left hTYk hc0) B1
  -- the coordinate of the head of `k`
  set h : ℝ := t - c * Tk with hh
  have hh0 : 0 < h := by rw [hh]; linarith
  have hhT : h ≤ Tj := by
    have a : sj * Tj ≤ 1 * Tj := mul_le_mul_of_nonneg_right sj1 hTj.le
    have b : sk * (Tk * c) ≤ 1 * (Tk * c) := mul_le_mul_of_nonneg_right sk1 (mul_nonneg hTk.le hc0.le)
    rw [hh, htval]; nlinarith
  have hHkc : toV2 (C.V (k + 1) - C.V j) = (h * dj.1, h * dj.2) := by
    have a := congrArg Prod.fst hX'
    have b := congrArg Prod.snd hX'
    simp only [toV2, PiLp.sub_apply] at a b
    unfold toV2
    ext <;> simp only [PiLp.sub_apply]
    · rw [hk1] at ak1; rw [hh, hc]; linear_combination ak1 + a
    · rw [hk2] at ak2; rw [hh, hc]; linear_combination ak2 + b
  rcases lt_or_eq_of_le hhT with hlt | heq
  swap
  · exfalso
    have e1 := param_point hTj hHj hHkc
    rw [heq, div_self hTj.ne', one_smul] at e1
    have : C.V (k + 1) = C.V (j + 1) := by rw [e1]; abel
    exact hjk (add_right_cancel (C.inj this)).symm
  -- the head of `j` lies strictly inside the segment of `k`
  by_contra hside
  have hbj : (C.E k).left = !(C.E j).left := by
    have key : ∀ a b : Bool, ¬ a = b → a = !b := by decide
    exact key _ _ hside
  -- the first non-`a` side after the run of `j`
  have hrun : ∃ i U1, Side D i dj (C.E j).left (C.V (j + 1)) U1 ∧ dist (C.V (j + 1)) U1 ≠ slen D 0 ∧
      ∃ u : ℝ, Tj < u ∧ u ≤ TYj ∧ toV2 (U1 - C.V j) = (u * dj.1, u * dj.2) := by
    cases hl : (C.E j).left
    · obtain ⟨P, e0, R, hdec, -, -, hnot, he0⟩ := ((C.E j).hrunF hl).1
      obtain ⟨-, wsuf⟩ := RG.walkR_split (C.E j).W2 hdec
      have hmem : e0 ∈ (C.E j).L2 := by rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hS := RG.walkR_mem_step (C.E j).W2 e0 hmem
      refine ⟨e0.1, e0.2.2, ?_, he0 ▸ hnot, ?_⟩
      · simp only [Side, Bool.false_eq_true, if_false]
        rw [he0]; exact hS
      · have hS' := hS
        obtain ⟨-, -, -, -, -, -, -, -, hp, -⟩ := hS'
        obtain ⟨m, hm, hmw⟩ := hp.smul
        obtain ⟨R1, hR1, hRe, -⟩ := RG.walkR_progress (walkR_cons_tail wsuf)
        have m1 := congrArg Prod.fst hmw
        have m2 := congrArg Prod.snd hmw
        have r1 := congrArg Prod.fst hRe
        have r2 := congrArg Prod.snd hRe
        simp only [toV2, PiLp.sub_apply] at m1 m2 r1 r2
        have hH1 : e0.2.1 0 = C.V (j + 1) 0 := by rw [← he0]
        have hH2 : e0.2.1 1 = C.V (j + 1) 1 := by rw [← he0]
        have m1' : e0.2.2 0 - e0.2.1 0 = m * (C.E j).d.1 := by
          have : (neg2 (C.E j).d).1 = -(C.E j).d.1 := rfl
          rw [this] at m1; linear_combination (-1 : ℝ) * m1
        have m2' : e0.2.2 1 - e0.2.1 1 = m * (C.E j).d.2 := by
          have : (neg2 (C.E j).d).2 = -(C.E j).d.2 := rfl
          rw [this] at m2; linear_combination (-1 : ℝ) * m2
        refine ⟨Tj + m, by linarith, ?_, ?_⟩
        · have y1 := congrArg Prod.fst hYj
          have y2 := congrArg Prod.snd hYj
          simp only [toV2, PiLp.sub_apply] at y1 y2
          have z1 : (TYj - (Tj + m) - R1) * dj.1 = 0 := by
            rw [← hdj] at y1 r1 m1'
            linear_combination r1 - y1 + aj1 + m1' + hH1
          have z2 : (TYj - (Tj + m) - R1) * dj.2 = 0 := by
            rw [← hdj] at y2 r2 m2'
            linear_combination r2 - y2 + aj2 + m2' + hH2
          have : TYj - (Tj + m) - R1 = 0 := by
            by_contra hne
            exact hdj0 (Prod.ext ((mul_eq_zero.mp z1).resolve_left hne) ((mul_eq_zero.mp z2).resolve_left hne))
          linarith
        · rw [← hdj] at m1' m2'
          unfold toV2
          ext <;> simp only [PiLp.sub_apply]
          · linear_combination aj1 + hH1 + m1'
          · linear_combination aj2 + hH2 + m2'
    · obtain ⟨P, e0, R, hdec, -, -, hnot, he0⟩ := ((C.E j).hrunT hl).1
      obtain ⟨-, wsuf⟩ := RG.walkT_split (C.E j).W1 hdec
      have hmem : e0 ∈ (C.E j).L1 := by rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hS := RG.walkT_mem_step (C.E j).W1 e0 hmem
      refine ⟨e0.1, e0.2.2, ?_, he0 ▸ hnot, ?_⟩
      · simp only [Side, if_true]
        rw [he0]; exact hS
      · have hS' := hS
        obtain ⟨-, -, -, -, -, -, -, -, hp, -⟩ := hS'
        obtain ⟨m, hm, hmw⟩ := hp.smul
        obtain ⟨R1, hR1, hRe, -⟩ := RG.walkT_progress (walkT_cons_tail wsuf)
        have m1 := congrArg Prod.fst hmw
        have m2 := congrArg Prod.snd hmw
        have r1 := congrArg Prod.fst hRe
        have r2 := congrArg Prod.snd hRe
        simp only [toV2, PiLp.sub_apply] at m1 m2 r1 r2
        have hH1 : e0.2.1 0 = C.V (j + 1) 0 := by rw [← he0]
        have hH2 : e0.2.1 1 = C.V (j + 1) 1 := by rw [← he0]
        refine ⟨Tj + m, by linarith, ?_, ?_⟩
        · have y1 := congrArg Prod.fst hYj
          have y2 := congrArg Prod.snd hYj
          simp only [toV2, PiLp.sub_apply] at y1 y2
          have z1 : (TYj - (Tj + m) - R1) * dj.1 = 0 := by
            rw [← hdj] at y1 r1 m1
            linear_combination r1 - y1 + aj1 + m1 + hH1
          have z2 : (TYj - (Tj + m) - R1) * dj.2 = 0 := by
            rw [← hdj] at y2 r2 m2
            linear_combination r2 - y2 + aj2 + m2 + hH2
          have : TYj - (Tj + m) - R1 = 0 := by
            by_contra hne
            exact hdj0 (Prod.ext ((mul_eq_zero.mp z1).resolve_left hne) ((mul_eq_zero.mp z2).resolve_left hne))
          linarith
        · rw [← hdj] at m1 m2
          unfold toV2
          ext <;> simp only [PiLp.sub_apply]
          · linear_combination aj1 + hH1 + m1
          · linear_combination aj2 + hH2 + m2
  obtain ⟨i, U1, hSe, hlen, u, hu, huY, hU1⟩ := hrun
  -- the side of the run of `k` just beyond the head of `j`
  set sT : ℝ := (t - Tj) / c with hsT
  have sT0 : 0 < sT := div_pos (by linarith) hc0
  have sTk : sT ≤ Tk := by
    rw [hsT, div_le_iff₀ hc0]
    have h1 : t - c * Tk < Tj := hlt
    have h2 : Tk * c = c * Tk := mul_comm _ _
    linarith
  have krun : ∃ i' A' B', ∃ v0 v1 : ℝ, Side D i' dk (C.E k).left A' B' ∧ dist A' B' = slen D 0 ∧
      toV2 (A' - C.V k) = (v0 * dk.1, v0 * dk.2) ∧ toV2 (B' - C.V k) = (v1 * dk.1, v1 * dk.2) ∧ v0 < sT ∧ sT ≤ v1 := by
    cases hl : (C.E k).left
    · obtain ⟨P, e0, R, hdec, -, hall, -, he0⟩ := ((C.E k).hrunF hl).1
      obtain ⟨wr0, -⟩ := RG.walkR_split (C.E k).W2 hdec
      have wr := walkR_end wr0 he0
      obtain ⟨e, he, v0, v1, a, b, c0, c1⟩ := RG.walkR_cover' wr (hdk ▸ hHk) (C.E k).hd sT sT0 sTk
      refine ⟨e.1, e.2.1, e.2.2, v0, v1, ?_, hall e he, a, b, c0, c1⟩
      simp only [Side, Bool.false_eq_true, if_false]
      exact RG.walkR_mem_step wr e he
    · obtain ⟨P, e0, R, hdec, -, hall, -, he0⟩ := ((C.E k).hrunT hl).1
      obtain ⟨wr0, -⟩ := RG.walkT_split (C.E k).W1 hdec
      have wr := walkT_end wr0 he0
      obtain ⟨e, he, v0, v1, a, b, c0, c1⟩ := RG.walkT_cover' wr (hdk ▸ hHk) (C.E k).hd sT sT0 sTk
      refine ⟨e.1, e.2.1, e.2.2, v0, v1, ?_, hall e he, a, b, c0, c1⟩
      simp only [Side, if_true]
      exact RG.walkT_mem_step wr e he
  obtain ⟨i', A', B', v0, v1, hSk, hlenk, hA', hB', c0, c1⟩ := krun
  have hpar' : Par (neg2 dj) dk := by
    have e : dk = (-(c * dj.1), -(c * dj.2)) := hdir
    refine ⟨?_, ?_⟩
    · rw [e]; unfold crs neg2; ring
    · rw [e]
      have : dt (neg2 dj) (-(c * dj.1), -(c * dj.2)) = c * (dj.1 ^ 2 + dj.2 ^ 2) := by unfold dt neg2; ring
      rw [this]; exact mul_pos hc0 hnsq
  have hflip := side_flip hpar' hSk
  rw [hbj, Bool.not_not] at hflip
  -- coordinates along `dj`
  have coord : ∀ (P : Plane) (v : ℝ), toV2 (P - C.V k) = (v * dk.1, v * dk.2) →
      toV2 (P - C.V j) = ((t - c * v) * dj.1, (t - c * v) * dj.2) := by
    intro P v hP
    have e : P - C.V j = (P - C.V k) + (C.V k - C.V j) := by abel
    have a1 := congrArg Prod.fst hP
    have a2 := congrArg Prod.snd hP
    have b1 := congrArg Prod.fst hX'
    have b2 := congrArg Prod.snd hX'
    simp only [toV2, PiLp.sub_apply] at a1 a2 b1 b2
    rw [e]
    unfold toV2
    ext <;> simp only [PiLp.add_apply, PiLp.sub_apply]
    · rw [a1, b1, hk1, hc]; ring
    · rw [a2, b2, hk2, hc]; ring
  have cA := coord A' v0 hA'
  have cB := coord B' v1 hB'
  have vc0 : c * v0 < t - Tj := by
    have := mul_lt_mul_of_pos_left c0 hc0
    rwa [hsT, mul_div_cancel₀ _ hc0.ne'] at this
  have vc1 : t - Tj ≤ c * v1 := by
    have := mul_le_mul_of_nonneg_left c1 hc0.le
    rwa [hsT, mul_div_cancel₀ _ hc0.ne'] at this
  -- a common inner point
  set w : ℝ := min u (t - c * v0) with hw
  have hwT : Tj < w := lt_min hu (by linarith)
  set m : ℝ := (Tj + w) / 2 with hm
  have mT : Tj < m := by rw [hm]; linarith
  have mu : m < u := by
    have : w ≤ u := min_le_left _ _
    rw [hm]; linarith
  have mk' : m < t - c * v0 := by
    have : w ≤ t - c * v0 := min_le_right _ _
    rw [hm]; linarith
  have mlo : t - c * v1 < m := by linarith
  set Z : Plane := C.V j + (m / Tj) • (C.V (j + 1) - C.V j) with hZ
  have hZc : toV2 (Z - C.V j) = (m * dj.1, m * dj.2) := toV2_param hTj hHj
  have z1 := step_point hTj hHj hHj hU1 hZc hu
  have z2 := step_point hTj hHj cB cA hZc (show t - c * v1 < t - c * v0 by linarith)
  have p1 : 0 < (m - Tj) / (u - Tj) := div_pos (by linarith) (by linarith)
  have p2 : (m - Tj) / (u - Tj) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have q1 : 0 < (m - (t - c * v1)) / (t - c * v0 - (t - c * v1)) := div_pos (by linarith) (by linarith)
  have q2 : (m - (t - c * v1)) / (t - c * v0 - (t - c * v1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have := side_len_eq hdj0 hSe hflip p1 p2 q1 q2 (z1.symm.trans z2)
  rw [dist_comm B' A', hlenk] at this
  exact hlen this

end

end Erdos634.Draft.LaczFormal.Wk106
