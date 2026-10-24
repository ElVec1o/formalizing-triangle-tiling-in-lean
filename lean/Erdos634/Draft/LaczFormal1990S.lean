import Mathlib
import Erdos634.Draft.LaczFormal1990R
import Erdos634.CongruentAngles
import Erdos634.Draft.LaczFormal1990P
import Erdos634.Draft.KConjNormal
import Erdos634.TilePlacement

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part S: the walk along a rectangle side

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9, pp.343-345), Beeson-Zhang.
`side_lemma`: for a `CongruentRegionDissection` of `Rect W H` with `W` in `F = cotFieldOf model` and a ring hom
`psi : F -> R` such that (hsep) no two distinct vertex-types `j != j'` have both side lengths `sideOpp model j`, `sideOpp model j'`
in `F` with `0 <= psi m * psi m'`, there are `j`, `n > 0` with `W = n * sideOpp model j`.
Proof: bottom chain of tile edges (`LaczFormal1990N`), coordinates in `F` (`LaczFormal1990R`), conjugate tiles
(`LaczFormal1990P`) and the interval-disjointness / total-length argument (the signs `omega * psi(d_e) >= 0`).
Also `congruent_data` (a tile congruent to the model has, at each vertex, the model's angle and opposite side at one vertex).
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Laczkovich.L1990N Erdos634.Laczkovich.L1990M MeasureTheory Erdos634.RegionDissection Erdos634.Laczkovich.L1990L Erdos634.Laczkovich.L1990O Erdos634.Laczkovich.L1990P Erdos634.Laczkovich.L1990R

namespace Erdos634.Laczkovich.L1990S

theorem perm_shift : ∀ (σ : Equiv.Perm (Fin 3)) (l : Fin 3),
    (σ (l + 1) = σ l + 1 ∧ σ (l + 2) = σ l + 2) ∨ (σ (l + 1) = σ l + 2 ∧ σ (l + 2) = σ l + 1) := by
  decide

/-- A tile congruent to the model: its angle and opposite side at each vertex are those of the model at one vertex. -/
theorem congruent_data {T M : Tri} (h : T.Congruent M) :
    ∃ τ : Equiv.Perm (Fin 3), (∀ i j, dist (T.pts i) (T.pts j) = dist (M.pts (τ i)) (M.pts (τ j))) ∧
      ∀ l, angleAt T l = angleAt M (τ l) ∧ sideOpp T l = sideOpp M (τ l) := by
  obtain ⟨σ, hσ⟩ := h.dist_eq
  refine ⟨σ, hσ, fun l => ?_⟩
  have hne1 : T.pts (l + 1) ≠ T.pts l := fun h => by
    have := T.indep.injective h; revert this; fin_cases l <;> decide
  have hne2 : T.pts (l + 2) ≠ T.pts l := fun h => by
    have := T.indep.injective h; revert this; fin_cases l <;> decide
  have d1 := hσ (l + 1) l
  have d2 := hσ l (l + 2)
  have d3 := hσ (l + 1) (l + 2)
  have d2' : dist (T.pts (l + 2)) (T.pts l) = dist (M.pts (σ (l + 2))) (M.pts (σ l)) := by
    rw [dist_comm, d2, dist_comm]
  rcases perm_shift σ l with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at d1 d3; rw [e2] at d3 d2'
    refine ⟨?_, ?_⟩
    · unfold angleAt cornerAngle
      exact angle_of_sss (hpq := d1) (hqr := by rw [dist_comm, d2', dist_comm])
        (hpr := d3) hne1 hne2
    · unfold sideOpp; exact d3
  · rw [e1] at d1 d3; rw [e2] at d3 d2'
    refine ⟨?_, ?_⟩
    · unfold angleAt cornerAngle
      rw [EuclideanGeometry.angle_comm (V := Plane) (M.pts (σ l + 1))]
      exact angle_of_sss (hpq := d1) (hqr := by rw [dist_comm, d2', dist_comm])
        (hpr := by rw [d3, dist_comm]) hne1 hne2
    · unfold sideOpp; rw [d3, dist_comm]


theorem Chain.le_xa {N : ℕ} {R : RegionDissection N} {W u : ℝ} {l : List (BE N)} (h : Chain R W u l) :
    ∀ e ∈ l, u ≤ e.xa R := by
  induction h with
  | nil => simp
  | cons e l' he hl ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | h
    · exact le_rfl
    · exact le_trans (le_of_lt he.2.2.2.2.2) (ih e' h)

theorem Chain.pairwise {N : ℕ} {R : RegionDissection N} {W u : ℝ} {l : List (BE N)} (h : Chain R W u l) :
    l.Pairwise (fun e e' => e.xb R ≤ e'.xa R) := by
  induction h with
  | nil => simp
  | cons e l' he hl ih =>
    rw [List.pairwise_cons]
    exact ⟨fun e' he' => Chain.le_xa hl e' he', ih⟩

theorem Chain.nodup {N : ℕ} {R : RegionDissection N} {W u : ℝ} {l : List (BE N)} (h : Chain R W u l) :
    l.Nodup := by
  have hp := Chain.pairwise h
  have hok := h.ok
  refine List.Pairwise.imp_of_mem ?_ hp
  intro e e' he he' hle heq
  subst heq
  have := (hok e he).2.2.2.2.2
  linarith

/-- total length of pairwise disjoint open intervals inside `[a, b]`. -/
theorem sum_len_le {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Set.Ioo (lo i) (hi i)) (Set.Ioo (lo j) (hi j)))
    (hsub : ∀ i ∈ s, Set.Ioo (lo i) (hi i) ⊆ Set.Icc a b) (hlt : ∀ i ∈ s, lo i ≤ hi i) :
    ∑ i ∈ s, (hi i - lo i) ≤ b - a := by
  have hU : volume (⋃ i ∈ s, Set.Ioo (lo i) (hi i)) = ∑ i ∈ s, volume (Set.Ioo (lo i) (hi i)) :=
    measure_biUnion_finset (fun i hi j hj hij => hdisj i hi j hj hij) (fun i _ => measurableSet_Ioo)
  have hle : volume (⋃ i ∈ s, Set.Ioo (lo i) (hi i)) ≤ volume (Set.Icc a b) :=
    measure_mono (Set.iUnion₂_subset hsub)
  rw [hU] at hle
  simp only [Real.volume_Ioo, Real.volume_Icc] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => sub_nonneg.mpr (hlt i hi))] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp hle


theorem same_tile_eq {N : ℕ} {R : RegionDissection N} {W H : ℝ} (hreg : R.region = Rect W H) {e e' : BE N}
    (he : e.Ok R) (he' : e'.Ok R) (hi : e.i = e'.i) : e = e' := by
  obtain ⟨i, a, b, k⟩ := e
  obtain ⟨i', a', b', k'⟩ := e'
  simp only at hi; subst hi
  have hk := apex_pos hreg he
  have hk' := apex_pos hreg he'
  obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := he
  obtain ⟨hab', hak', hbk', ha', hb', hlt'⟩ := he'
  simp only at *
  have h1 : a' ≠ k := fun h => by rw [h] at ha'; linarith
  have h2 : b' ≠ k := fun h => by rw [h] at hb'; linarith
  have h3 : k' ≠ a := fun h => by rw [← h] at ha; linarith
  have h4 : k' ≠ b := fun h => by rw [← h] at hb; linarith
  rcases fin3_same_tile a b k a' b' k' hab hak hbk hab' hak' hbk' h1 h2 h3 h4 with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
  · subst r1; subst r2; subst r3; rfl
  · exfalso; subst r1; subst r2
    simp only [BE.xa, BE.xb] at hlt hlt'; linarith

theorem dist_of_same_y (p q : Plane) (h : p 1 = q 1) : dist p q = |p 0 - q 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, h, Real.dist_eq]
  exact Real.sqrt_sq_eq_abs _

theorem three_cases {a b k : Fin 3} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    ∀ l : Fin 3, l = a ∨ l = b ∨ l = k := by
  revert hab hak hbk; revert a b k; decide

theorem width_eq_sideOpp {N : ℕ} {R : RegionDissection N} {e : BE N} (he : e.Ok R) :
    e.xb R - e.xa R = sideOpp (R.tile e.i) e.k := by
  obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := he
  have hd : ∀ (x y : Fin 3), x ≠ y → x ≠ e.k → y ≠ e.k → (R.tile e.i).pts x 1 = 0 → (R.tile e.i).pts y 1 = 0 →
      (R.tile e.i).pts x 0 < (R.tile e.i).pts y 0 →
      dist ((R.tile e.i).pts x) ((R.tile e.i).pts y) = (R.tile e.i).pts y 0 - (R.tile e.i).pts x 0 := by
    intro x y _ _ _ hx hy hxy
    rw [dist_of_same_y _ _ (by rw [hx, hy]), abs_of_neg (by linarith)]; ring
  have hset : (e.a = e.k + 1 ∧ e.b = e.k + 2) ∨ (e.a = e.k + 2 ∧ e.b = e.k + 1) := by
    revert hab hak hbk; generalize e.a = a; generalize e.b = b; generalize e.k = k
    revert a b k; decide
  unfold sideOpp
  simp only [BE.xa, BE.xb] at *
  rcases hset with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact (hd e.a e.b hab hak hbk ha hb hlt).symm
  · rw [← h1, ← h2, dist_comm]; exact (hd e.a e.b hab hak hbk ha hb hlt).symm

theorem apex_ne_zero_of_base (S : Tri) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : S.pts i 1 = 0) (hj : S.pts j 1 = 0) : S.pts k 1 ≠ 0 := by
  intro hk
  refine two_vertices_on_line S Erdos634.Laczkovich.L1990N.pr1 0 Erdos634.Laczkovich.L1990N.pr1_ne (fun l => ?_)
  rcases three_cases hij hik hjk l with rfl | rfl | rfl
  · simpa using hi
  · simpa using hj
  · simpa using hk


theorem base_overlap_unord {S T : Tri} (hd : Disjoint (interior S.carrier) (interior T.carrier))
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (hi : S.pts i 1 = 0) (hj : S.pts j 1 = 0) (hne : S.pts i 0 ≠ S.pts j 0)
    (hi' : T.pts i' 1 = 0) (hj' : T.pts j' 1 = 0) (hne' : T.pts i' 0 ≠ T.pts j' 0)
    (hsame : 0 < S.pts k 1 * T.pts k' 1) :
    ¬ (max (min (S.pts i 0) (S.pts j 0)) (min (T.pts i' 0) (T.pts j' 0)) <
        min (max (S.pts i 0) (S.pts j 0)) (max (T.pts i' 0) (T.pts j' 0))) := by
  intro hov
  rcases lt_or_gt_of_ne hne with h | h <;> rcases lt_or_gt_of_ne hne' with h' | h'
  · rw [min_eq_left h.le, max_eq_right h.le, min_eq_left h'.le, max_eq_right h'.le] at hov
    exact base_overlap hd hij hik hjk hij' hik' hjk' hi hj h hi' hj' h' hsame hov
  · rw [min_eq_left h.le, max_eq_right h.le, min_eq_right h'.le, max_eq_left h'.le] at hov
    exact base_overlap hd hij hik hjk hij'.symm hjk' hik' hi hj h hj' hi' h' hsame hov
  · rw [min_eq_right h.le, max_eq_left h.le, min_eq_left h'.le, max_eq_right h'.le] at hov
    exact base_overlap hd hij.symm hjk hik hij' hik' hjk' hj hi h hi' hj' h' hsame hov
  · rw [min_eq_right h.le, max_eq_left h.le, min_eq_right h'.le, max_eq_left h'.le] at hov
    exact base_overlap hd hij.symm hjk hik hij'.symm hjk' hik'
      hj hi h hj' hi' h' hsame hov


theorem sign_of_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (ω : ℝ) (hsum : ∑ i ∈ s, f i = ω)
    (habs : ∑ i ∈ s, |f i| ≤ |ω|) : ∀ i ∈ s, 0 ≤ ω * f i := by
  set σ : ℝ := if 0 < ω then 1 else -1 with hσ
  have hσ2 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hσω : σ * ω = |ω| := by
    rw [hσ]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rcases lt_or_ge ω 0 with h' | h'
      · rw [abs_of_neg h']; ring
      · have : ω = 0 := le_antisymm (not_lt.mp h) h'
        simp [this]
  have hω : ω = σ * |ω| := by
    rw [← hσω, ← mul_assoc]
    have : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
    rw [this, one_mul]
  have hle : ∀ i ∈ s, σ * f i ≤ |f i| := by
    intro i _
    calc σ * f i ≤ |σ * f i| := le_abs_self _
      _ = |f i| := by rw [abs_mul, hσ2, one_mul]
  have hsum2 : ∑ i ∈ s, σ * f i = |ω| := by rw [← Finset.mul_sum, hsum, hσω]
  have hz : ∑ i ∈ s, (|f i| - σ * f i) = 0 := by
    have h1 : 0 ≤ ∑ i ∈ s, (|f i| - σ * f i) := Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hle i hi)
    have h2 : ∑ i ∈ s, (|f i| - σ * f i) ≤ 0 := by
      rw [Finset.sum_sub_distrib, hsum2]; linarith
    linarith
  have hzi := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => sub_nonneg.mpr (hle i hi))).mp hz
  intro i hi
  have h0 := hzi i hi
  have : σ * f i = |f i| := by linarith
  have hnn : 0 ≤ σ * f i := by rw [this]; exact abs_nonneg _
  rw [hω]
  calc 0 ≤ |ω| * (σ * f i) := mul_nonneg (abs_nonneg _) hnn
    _ = σ * |ω| * f i := by ring


/-- the model vertex corresponding to the apex of an edge (via a chosen congruence permutation). -/
noncomputable def tauOf {N : ℕ} (C : CongruentRegionDissection N) (i : Fin N) : Equiv.Perm (Fin 3) :=
  Classical.choose (congruent_data (C.tiles_congruent i))

theorem tauOf_spec {N : ℕ} (C : CongruentRegionDissection N) (i : Fin N) (l : Fin 3) :
    angleAt (C.tile i) l = angleAt C.model (tauOf C i l) ∧
      sideOpp (C.tile i) l = sideOpp C.model (tauOf C i l) :=
  (Classical.choose_spec (congruent_data (C.tiles_congruent i))).2 l

theorem tauOf_dist {N : ℕ} (C : CongruentRegionDissection N) (i : Fin N) (a b : Fin 3) :
    dist ((C.tile i).pts a) ((C.tile i).pts b) = dist (C.model.pts (tauOf C i a)) (C.model.pts (tauOf C i b)) :=
  (Classical.choose_spec (congruent_data (C.tiles_congruent i))).1 a b

noncomputable def tyOf {N : ℕ} (C : CongruentRegionDissection N) (e : BE N) : Fin 3 := tauOf C e.i e.k

theorem width_ty {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hreg : C.region = Rect W H) {e : BE N}
    (he : e.Ok C.toRegionDissection) :
    e.xb C.toRegionDissection - e.xa C.toRegionDissection = sideOpp C.model (tyOf C e) := by
  rw [width_eq_sideOpp he]
  exact (tauOf_spec C e.i e.k).2

theorem uIcc_of_RectI {ω z : ℝ} (hω : ω ≠ 0) (h1 : 0 ≤ ω * z) (h2 : ω * z ≤ ω * ω) :
    min 0 ω ≤ z ∧ z ≤ max 0 ω := by
  rcases lt_or_gt_of_ne hω with h | h
  · rw [min_eq_right h.le, max_eq_left h.le]; constructor <;> nlinarith
  · rw [min_eq_left h.le, max_eq_right h.le]; constructor <;> nlinarith

theorem side_lemma_chain {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (hWF : W ∈ cotFieldOf C.model) (ψ : ↥(cotFieldOf C.model) →+* ℝ)
    (hsep : ∀ j j' : Fin 3, j ≠ j' → ∀ m m' : ↥(cotFieldOf C.model),
        (m : ℝ) = sideOpp C.model j → (m' : ℝ) = sideOpp C.model j' → 0 ≤ ψ m * ψ m' → False) :
    ∃ (l : List (BE N)) (j : Fin 3), Chain C.toRegionDissection W 0 l ∧ l ≠ [] ∧ ∀ e ∈ l, tyOf C e = j := by
  classical
  have hreg' : C.toRegionDissection.region = Rect W H := hreg
  obtain ⟨l, hl⟩ := exists_chain hreg' hH.le hW.le
  have hok := hl.ok
  have hlne : l ≠ [] := by
    intro h
    rcases Chain.first_or hl with ⟨_, h2⟩ | ⟨e, he, _⟩
    · exact hW.ne h2
    · simp [h] at he
  obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil l hlne
  have hN : 0 < N := Fin.pos e0.i
  have hmem := coords_in_cotField C hW hH hreg hWF
  let c : Fin N → Fin 3 → Fin 2 → ↥(cotFieldOf C.model) := fun i k v => ⟨(C.tile i).pts k v, hmem i k v⟩
  have hc : ∀ i k v, (C.tile i).pts k v = (cotFieldOf C.model).subtype (c i k v) := fun _ _ _ => rfl
  let Wf : ↥(cotFieldOf C.model) := ⟨W, hWF⟩
  let Hf : ↥(cotFieldOf C.model) := ⟨H, H_mem C hW hH hreg hWF⟩
  have hP : ∀ i, |(C.tile i).det| = |(C.tile ⟨0, hN⟩).det| := fun i =>
    (Erdos634.KConj.abs_det_congr (C.tiles_congruent i)).trans
      (Erdos634.KConj.abs_det_congr (C.tiles_congruent ⟨0, hN⟩)).symm
  obtain ⟨R', hR'pts, hR'sub⟩ := conj_rect_tiles hN C.toRegionDissection (cotFieldOf C.model).subtype ψ c hc Wf Hf hW hH hreg' _ hP
  set ω : ℝ := ψ Wf with hω
  set η : ℝ := ψ Hf with hη
  have hWf0 : Wf ≠ 0 := fun h => hW.ne' (by exact congrArg Subtype.val h)
  have hHf0 : Hf ≠ 0 := fun h => hH.ne' (by exact congrArg Subtype.val h)
  have hω0 : ω ≠ 0 := fun h => hWf0 (ψ.injective (by rw [map_zero]; exact h))
  have hη0 : η ≠ 0 := fun h => hHf0 (ψ.injective (by rw [map_zero]; exact h))
  -- per-edge data
  have hbase : ∀ e ∈ l, (C.tile e.i).pts e.a 1 = 0 ∧ (C.tile e.i).pts e.b 1 = 0 := fun e he =>
    ⟨(hok e he).2.2.2.1, (hok e he).2.2.2.2.1⟩
  have hca : ∀ e ∈ l, c e.i e.a 1 = 0 := fun e he => Subtype.ext (hbase e he).1
  have hcb : ∀ e ∈ l, c e.i e.b 1 = 0 := fun e he => Subtype.ext (hbase e he).2
  let xaF : BE N → ↥(cotFieldOf C.model) := fun e => c e.i e.a 0
  let xbF : BE N → ↥(cotFieldOf C.model) := fun e => c e.i e.b 0
  have hxaF : ∀ e, ((xaF e : ↥(cotFieldOf C.model)) : ℝ) = e.xa C.toRegionDissection := fun e => rfl
  have hxbF : ∀ e, ((xbF e : ↥(cotFieldOf C.model)) : ℝ) = e.xb C.toRegionDissection := fun e => rfl
  let σ : BE N → ℝ := fun e => ψ (xbF e) - ψ (xaF e)
  -- conjugate coordinates
  have cpa0 : ∀ e ∈ l, (R'.tile e.i).pts e.a 0 = ψ (xaF e) := fun e he => hR'pts _ _ _
  have cpb0 : ∀ e ∈ l, (R'.tile e.i).pts e.b 0 = ψ (xbF e) := fun e he => hR'pts _ _ _
  have cpa1 : ∀ e ∈ l, (R'.tile e.i).pts e.a 1 = 0 := fun e he => by
    rw [hR'pts, hca e he, map_zero]
  have cpb1 : ∀ e ∈ l, (R'.tile e.i).pts e.b 1 = 0 := fun e he => by
    rw [hR'pts, hcb e he, map_zero]
  have hne_ab : ∀ e ∈ l, ψ (xaF e) ≠ ψ (xbF e) := by
    intro e he h
    have := ψ.injective h
    have h2 := (hok e he).2.2.2.2.2
    have : e.xa C.toRegionDissection = e.xb C.toRegionDissection := by
      rw [← hxaF, ← hxbF, this]
    linarith
  have hverts : ∀ (e : BE N) (m : Fin 3), (R'.tile e.i).pts m ∈ RectI ω η := fun e m =>
    hR'sub e.i (subset_convexHull ℝ _ ⟨m, rfl⟩)
  have hapex : ∀ e ∈ l, 0 < η * (R'.tile e.i).pts e.k 1 := by
    intro e he
    obtain ⟨hab, hak, hbk, _, _, _⟩ := hok e he
    have h0 : (R'.tile e.i).pts e.k 1 ≠ 0 :=
      apex_ne_zero_of_base (R'.tile e.i) hab hak hbk (cpa1 e he) (cpb1 e he)
    have h1 := (hverts e e.k).2.2.1
    rcases h1.eq_or_lt with h | h
    · exfalso
      rcases mul_eq_zero.mp h.symm with h' | h'
      · exact hη0 h'
      · exact h0 h'
    · exact h
  have hdisj : ∀ e ∈ l, ∀ e' ∈ l, e ≠ e' →
      Disjoint (Set.Ioo (min (ψ (xaF e)) (ψ (xbF e))) (max (ψ (xaF e)) (ψ (xbF e))))
        (Set.Ioo (min (ψ (xaF e')) (ψ (xbF e'))) (max (ψ (xaF e')) (ψ (xbF e')))) := by
    intro e he e' he' hne
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro p ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩
    have hti : e.i ≠ e'.i := fun h => hne (same_tile_eq hreg' (hok e he) (hok e' he') h)
    obtain ⟨hab, hak, hbk, _, _, _⟩ := hok e he
    obtain ⟨hab', hak', hbk', _, _, _⟩ := hok e' he'
    have hsame : 0 < (R'.tile e.i).pts e.k 1 * (R'.tile e'.i).pts e'.k 1 := by
      have h1 := hapex e he
      have h2 := hapex e' he'
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos h1 h2, sq_nonneg η, mul_self_nonneg η]
    have key := base_overlap_unord (R'.interiors_disjoint hti) hab hak hbk hab' hak' hbk'
      (cpa1 e he) (cpb1 e he) (by rw [cpa0 e he, cpb0 e he]; exact hne_ab e he)
      (cpa1 e' he') (cpb1 e' he') (by rw [cpa0 e' he', cpb0 e' he']; exact hne_ab e' he') hsame
    rw [cpa0 e he, cpb0 e he, cpa0 e' he', cpb0 e' he'] at key
    exact key (lt_trans (max_lt hp1 hp3) (lt_min hp2 hp4))
  have hlnd : l.Nodup := Chain.nodup hl
  have hvb : ∀ e ∈ l, min 0 ω ≤ ψ (xaF e) ∧ ψ (xaF e) ≤ max 0 ω ∧ min 0 ω ≤ ψ (xbF e) ∧ ψ (xbF e) ≤ max 0 ω := by
    intro e he
    have ha := uIcc_of_RectI hω0 (hverts e e.a).1 (hverts e e.a).2.1
    have hb := uIcc_of_RectI hω0 (hverts e e.b).1 (hverts e e.b).2.1
    rw [cpa0 e he] at ha
    rw [cpb0 e he] at hb
    exact ⟨ha.1, ha.2, hb.1, hb.2⟩
  have hsumle := sum_len_le l.toFinset
    (fun e => min (ψ (xaF e)) (ψ (xbF e))) (fun e => max (ψ (xaF e)) (ψ (xbF e))) (min 0 ω) (max 0 ω)
    (min_le_max) (fun e he e' he' hne => hdisj e (List.mem_toFinset.mp he) e' (List.mem_toFinset.mp he') hne)
    (fun e he p hp => by
      have := hvb e (List.mem_toFinset.mp he)
      exact ⟨le_trans (le_min this.1 this.2.2.1) hp.1.le, le_trans hp.2.le (max_le this.2.1 this.2.2.2)⟩)
    (fun e _ => min_le_max)
  have hmm : max 0 ω - min 0 ω = |ω| := by
    rcases le_total 0 ω with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos h]; ring
  have hwid : ∀ e, max (ψ (xaF e)) (ψ (xbF e)) - min (ψ (xaF e)) (ψ (xbF e)) = |σ e| := by
    intro e
    show _ = |ψ (xbF e) - ψ (xaF e)|
    rcases le_total (ψ (xaF e)) (ψ (xbF e)) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
  simp only [hwid, hmm] at hsumle
  -- the signed widths sum to `ω`
  have hsumF : (l.map (fun e => xbF e - xaF e)).sum = Wf := by
    apply Subtype.ext
    have h1 : (((l.map (fun e => xbF e - xaF e)).sum : ↥(cotFieldOf C.model)) : ℝ) =
        (l.map (fun e => e.xb C.toRegionDissection - e.xa C.toRegionDissection)).sum := by
      rw [AddSubmonoidClass.coe_list_sum, List.map_map]
      rfl
    rw [h1, hl.sum_width]; simp [Wf]
  have hsumσ : ∑ e ∈ l.toFinset, σ e = ω := by
    rw [List.sum_toFinset _ hlnd]
    have : (l.map σ) = l.map (fun e => ψ (xbF e - xaF e)) := by
      apply List.map_congr_left; intro e _; simp [σ, map_sub]
    rw [this, show (l.map fun e => ψ (xbF e - xaF e)) = (l.map fun e => xbF e - xaF e).map ψ from
      (List.map_map).symm, ← map_list_sum, hsumF]
  have hsign := sign_of_sum l.toFinset σ ω hsumσ hsumle
  -- types
  let ty : BE N → Fin 3 := tyOf C
  have hty : ∀ e ∈ l, e.xb C.toRegionDissection - e.xa C.toRegionDissection = sideOpp C.model (ty e) :=
    fun e he => width_ty C hreg' (hok e he)
  have hsame_ty : ∀ e ∈ l, ty e = ty e0 := by
    intro e he
    by_contra hne
    refine hsep (ty e) (ty e0) hne (xbF e - xaF e) (xbF e0 - xaF e0) ?_ ?_ ?_
    · show ((xbF e : ↥(cotFieldOf C.model)) : ℝ) - (xaF e : ℝ) = _
      rw [hxaF, hxbF]; exact hty e he
    · show ((xbF e0 : ↥(cotFieldOf C.model)) : ℝ) - (xaF e0 : ℝ) = _
      rw [hxaF, hxbF]; exact hty e0 he0
    · rw [map_sub, map_sub]
      have h1 := hsign e (List.mem_toFinset.mpr he)
      have h2 := hsign e0 (List.mem_toFinset.mpr he0)
      simp only [σ] at h1 h2
      by_contra hcon
      push Not at hcon
      have hω2 : 0 < ω * ω := mul_self_pos.mpr hω0
      nlinarith [mul_nonneg h1 h2, mul_neg_of_pos_of_neg hω2 hcon]
  exact ⟨l, ty e0, hl, hlne, hsame_ty⟩

theorem side_lemma {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (hWF : W ∈ cotFieldOf C.model) (ψ : ↥(cotFieldOf C.model) →+* ℝ)
    (hsep : ∀ j j' : Fin 3, j ≠ j' → ∀ m m' : ↥(cotFieldOf C.model),
        (m : ℝ) = sideOpp C.model j → (m' : ℝ) = sideOpp C.model j' → 0 ≤ ψ m * ψ m' → False) :
    ∃ (j : Fin 3) (n : ℕ), 0 < n ∧ W = n * sideOpp C.model j := by
  obtain ⟨l, j, hl, hlne, hty⟩ := side_lemma_chain C hW hH hreg hWF ψ hsep
  refine ⟨j, l.length, List.length_pos_iff.mpr hlne, ?_⟩
  have := hl.sum_width
  rw [sub_zero] at this
  rw [← this]
  have h2 : (l.map (fun e => e.xb C.toRegionDissection - e.xa C.toRegionDissection))
      = l.map (fun _ => sideOpp C.model j) := by
    apply List.map_congr_left; intro e he
    rw [width_ty C hreg (hl.ok e he), hty e he]
  rw [h2, List.map_const', List.sum_replicate, nsmul_eq_mul]

end Erdos634.Laczkovich.L1990S
