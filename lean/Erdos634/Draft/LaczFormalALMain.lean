import Erdos634.Draft.LaczFormalALZA3

/-!
# The induction for Lemma A(j): Claim Z by descent, the down-tile rule T(m), the rule A(m) (a-lattice)

Erdős \#634, base-`β` row, thick analogue of `M(j)` (Lemma A(j)).  Credit: the AI assistant (Lemma A(k) proposal), Beeson–Roșu,
Beeson, Laczkovich, Paliy.  UNAUDITED.  Axiom-clean; no `sorry`.  Port of `LaczFormalMJMain.lean` to the exchanged frame
`AF` (`e0` of length `a` along the base, `v` of length `c` along the left leg).
-/

namespace Erdos634.LaczAL

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.LaczJunction Erdos634.LaczJunction.Walk
  Erdos634.LaczJunction.Grammar Erdos634.Draft.TraceCovering Erdos634.LaczMJ Set

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ} {p q r : Fin 3}

namespace AF

variable (F : AF D e f α β γ p q r)

/-- **Claim Z**, by descending induction on `m - s'`: a far edge cannot pass through `D_{s'+1}`. -/
theorem ZA {H m lv : ℕ} (E : F.Env H m lv) :
    ∀ d s' : ℕ, s' + d = m →
      (s' + 1 ≤ m → F.Std lv m s' →
        F.StrL ((m : ℝ) + 1) (lv : ℝ) (F.Dp m lv ((s' : ℝ) + 1)) → False) := by
  intro d
  induction d with
  | zero =>
    intro s' hs' h
    omega
  | succ d ih =>
    intro s' hs'
    have IHZ' := ih (s' + 1) (by omega)
    have hc : (((s' + 1 : ℕ) : ℝ) + 1) = (s' : ℝ) + 1 + 1 := by push_cast; ring
    have IHZ : s' + 2 ≤ m → F.Std lv m (s' + 1) →
        F.StrL ((m : ℝ) + 1) (lv : ℝ) (F.Dp m lv ((s' : ℝ) + 1 + 1)) → False := by
      intro h2 hStd1 hstr
      exact IHZ' (by omega) hStd1 (by rw [hc]; exact hstr)
    exact fun hs hStd hpass => F.Zstep E hs hStd hpass IHZ

/-- **The down-tile rule `T(m)`**, from the rules `T(i)`, `A(i)` for `i < m`. -/
theorem Tmain {H m : ℕ} (hB : F.Bnd H) (IHT : ∀ i, i < m → F.TRule H i) (IHA : ∀ i, i < m → F.ARule H i) :
    F.TRule H m := by
  classical
  intro lv hrH hme hG hups
  have hnsJ := F.ns_J hB hrH hG (hups m le_rfl)
  have E : F.Env H m lv := ⟨hB, hrH, hme, IHT, IHA, hnsJ⟩
  -- Step A: the down tiles between the `m+1` up tiles
  have hDn : ∀ x : ℕ, x + 1 ≤ m → F.DownCell (x : ℝ) (lv : ℝ) := by
    intro x hx
    have h0 : x < m := by omega
    have h1 : lv + x + 1 ≤ H := by omega
    have h2 : x + 1 ≤ f - 1 := by omega
    have h3 : F.Ground lv (x + 1) := AF.Ground.mono F hG (by omega)
    have h4 : ∀ x'' : ℕ, x'' ≤ x → F.UpCell (x'' : ℝ) (lv : ℝ) := fun x'' hx'' => hups x'' (by omega)
    have h5 : F.TRule H x := IHT x h0
    exact h5 lv h1 h2 h3 h4
  have hStd0 : F.Std lv m 0 := by
    intro t ht
    have : t = 0 := by omega
    subst this
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simpa using hups x (by omega)
    · simpa using hDn x (by omega)
  have hJ0 : F.Dp m lv ((0 : ℕ) : ℝ) = F.pt ((m : ℝ) + 1) (lv : ℝ) := by
    unfold Dp; simp
  -- nothing straddles `D_1`
  have hnsD1 : ¬ F.StrL ((m : ℝ) + 1) (lv : ℝ) (F.Dp m lv (((0 : ℕ) : ℝ) + 1)) := by
    by_cases hm : 1 ≤ m
    · intro hstr
      exact F.ZA E m 0 (by omega) hm hStd0 hstr
    · have hm0 : m = 0 := by omega
      subst hm0
      apply F.ns_Dend 0 lv
      simp
  obtain ⟨-, hcov⟩ := F.lcov (s' := 0) E (by omega) hStd0 hnsD1
  obtain ⟨e', he', hends⟩ := hcov 0 (by omega)
  obtain ⟨hvt, hcF⟩ := chain_tileVerts he' (A := F.Dp m lv ((0 : ℕ) : ℝ)) (B := F.Dp m lv (((0 : ℕ) : ℝ) + 1))
    (by
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩)
  have hd := F.dist_Dp m lv ((0 : ℕ) : ℝ)
  rcases tv_bedge F.S hvt hd with ⟨h1, h2, -, -, -⟩ | ⟨h1, h2, -, -, -⟩
  swap
  · -- `γ` at `J`: a second `γ` next to the up tile `A_{m+1}`, impossible by the figure at `J`
    exfalso
    rw [hJ0] at hvt h1
    obtain ⟨iA, hiA⟩ := hups m le_rfl
    have hγA : (D.tile iA).localAngle (F.pt ((m : ℝ) + 1) (lv : ℝ)) = γ := (F.up_angles hiA).2.1
    have hne : iA ≠ e'.1 := by
      intro h
      obtain ⟨k, hk⟩ := (show TileVerts (D.tile iA) (F.pt (m : ℝ) (lv : ℝ)) (F.pt ((m : ℝ) + 1) (lv : ℝ))
        (F.pt (m : ℝ) ((lv : ℝ) + 1)) from hiA).vertex_A
      have := hcF k
      rw [← h] at this
      simp only [crossL_apply] at this
      rw [hk] at this
      have e1 : F.pt (m : ℝ) (lv : ℝ) - F.pt ((m : ℝ) + 1) (lv : ℝ) = -F.e0 := by rw [F.pt_sub]; module
      have e2 : cross (F.v - F.e0) (F.pt (m : ℝ) (lv : ℝ)) - cross (F.v - F.e0) (F.pt ((m : ℝ) + 1) (lv : ℝ)) =
          cross F.e0 F.v := by
        rw [← cross_sub_right, e1]; simp only [cross, PiLp.sub_apply, PiLp.neg_apply]; ring
      linarith [F.hcr]
    have hHr : (lv : ℝ) + m + 1 ≤ H := by exact_mod_cast hrH
    rcases Nat.eq_zero_or_pos lv with rfl | hlv
    · have hx : ((m : ℝ) + 1) < F.lam := by
        have : ((0 : ℕ) : ℝ) + m + 1 ≤ H := hHr
        linarith [hB.1]
      obtain ⟨hfr, hnv⟩ := F.base_front (x := (m : ℝ) + 1) (by positivity) hx
      simp only [Nat.cast_zero] at hγA h1
      exact no_double_gamma_S F.S hfr hnv hne hγA h1
    · obtain ⟨lv0, rfl⟩ : ∃ lv0, lv = lv0 + 1 := ⟨lv - 1, by omega⟩
      obtain ⟨iγ, iβ, iα, hγ, hβ, hα, hbγ, hbβ, hbα⟩ :=
        F.ground_junction (ρ := lv0) (k := m + 1) (x := m + 1) hG (by omega) le_rfl
      have hJc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hcast : (((lv0 + 1 : ℕ)) : ℝ) = (lv0 : ℝ) + 1 := by push_cast; ring
      rw [hJc] at hγ hβ hα
      rw [hcast] at hγA h1 hHr
      have hint : F.pt ((m : ℝ) + 1) ((lv0 : ℝ) + 1) ∈ interior D.target.carrier := by
        apply F.pt_interior (by linarith) (by positivity)
        exact (F.latOK hB (by linarith) (by positivity) (by linarith)).2.2
      have hnbA : ¬ F.Below ((lv0 + 1 : ℕ) : ℝ) iA :=
        F.not_below_of_TV hiA (by rw [F.ht_pt, hcast]; linarith)
      have hnbF : ¬ F.Below ((lv0 + 1 : ℕ) : ℝ) e'.1 := by
        obtain ⟨k, hk⟩ := hvt.vertex_B
        refine F.not_below_of_vertex (k := k) ?_
        rw [hk]
        have : F.Dp m (lv0 + 1) (((0 : ℕ) : ℝ) + 1) = F.pt (m : ℝ) (((lv0 + 1 : ℕ) : ℝ) + 1) := by
          unfold Dp; congr 1 <;> simp
        rw [this, F.ht_pt]
        linarith
      have hne1 : iγ ≠ iA := fun h => hnbA (h ▸ hbγ)
      have hne2 : iγ ≠ e'.1 := fun h => hnbF (h ▸ hbγ)
      have c1 := cnt_ge_three hne1 hne2 hne hγ hγA h1
      have c2 := cnt_ge_one hα
      have hfig := ifig F.S hint
      omega
  -- `α` at `J`, `γ` at `D_1`: the standard down tile
  · rw [hJ0] at hvt h1
    have hD1 : F.Dp m lv (((0 : ℕ) : ℝ) + 1) = F.pt (m : ℝ) ((lv : ℝ) + 1) := by
      unfold Dp; congr 1 <;> simp
    rw [hD1] at hvt
    have hu : F.pt (m : ℝ) ((lv : ℝ) + 1) - F.pt ((m : ℝ) + 1) (lv : ℝ) = F.v - F.e0 := by
      rw [F.pt_sub]; module
    have hZc : cross (F.v - F.e0) ((D.tile e'.1).pts (e'.2 + 2)) ≤
        cross (F.v - F.e0) (F.pt ((m : ℝ) + 1) (lv : ℝ)) := by
      have := hcF (e'.2 + 2)
      simpa [crossL_apply] using this
    have hcr := tv_cross_ne hvt
    rw [hu] at hcr
    have hside : cross (F.pt (m : ℝ) ((lv : ℝ) + 1) - F.pt ((m : ℝ) + 1) (lv : ℝ))
        ((D.tile e'.1).pts (e'.2 + 2) - F.pt ((m : ℝ) + 1) (lv : ℝ)) < 0 := by
      rw [hu]
      have : cross (F.v - F.e0) ((D.tile e'.1).pts (e'.2 + 2) - F.pt ((m : ℝ) + 1) (lv : ℝ)) ≤ 0 := by
        rw [cross_sub_right]; linarith
      exact lt_of_le_of_ne this hcr
    have hZ := F.third_down (x := (m : ℝ)) (y := (lv : ℝ)) hvt h1 hside
    exact ⟨e'.1, by rw [hZ] at hvt; exact hvt⟩

/-- The `e0`-coordinate of a point. -/
noncomputable def xc (z : Plane) : ℝ := cross (z - D.target.pts p) F.v / cross F.e0 F.v

theorem xc_pt (x y : ℝ) : F.xc (F.pt x y) = x := by
  unfold xc
  have : F.pt x y - D.target.pts p = x • F.e0 + y • F.v := by simp only [pt]; abel
  rw [this, cross_add_left_, cross_smul_left_, cross_smul_left_, Erdos634.Geometry.cross_self]
  field_simp [F.hcr.ne']
  ring

theorem xc_add_e0 (z : Plane) (t : ℝ) : F.xc (z + t • F.e0) = F.xc z + t := by
  unfold xc
  rw [add_sub_right_comm, cross_add_left_, cross_smul_left_, add_div]
  field_simp [F.hcr.ne']

theorem ht_add_e0 (z : Plane) (t : ℝ) : F.ht (z + t • F.e0) = F.ht z := by
  unfold ht
  rw [add_sub_right_comm, cross_add_right, cross_smul_right, Erdos634.Geometry.cross_self]; simp

/-- A tile with a vertex `K = J + t e0` (`t > 0`) is neither the up tile `(m, lv)` nor the down tile `(m, lv)`. -/
theorem Y_ne_up {i iA : Fin N} {m lv : ℕ} {K Z : Plane} {t : ℝ} (ht : 0 < t)
    (hv : TileVerts (D.tile i) (F.pt ((m : ℝ) + 1) (lv : ℝ)) K Z)
    (hK : K = F.pt ((m : ℝ) + 1) (lv : ℝ) + t • F.e0)
    (hiA : TileVerts (D.tile iA) (F.pt (m : ℝ) (lv : ℝ)) (F.pt ((m : ℝ) + 1) (lv : ℝ)) (F.pt (m : ℝ) ((lv : ℝ) + 1))) :
    i ≠ iA := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := hv.vertex_B
  have hx : F.xc K = (m : ℝ) + 1 + t := by rw [hK, F.xc_add_e0, F.xc_pt]
  have hh : F.ht K = (lv : ℝ) := by rw [hK, F.ht_add_e0, F.ht_pt]
  rcases hiA.pts_mem k with h0 | h0 | h0
  · rw [hk] at h0
    have := congrArg F.xc h0
    rw [F.xc_pt] at this; linarith
  · rw [hk] at h0
    have := congrArg F.xc h0
    rw [F.xc_pt] at this; linarith
  · rw [hk] at h0
    have := congrArg F.ht h0
    rw [F.ht_pt] at this; linarith

theorem Y_ne_down {i iD : Fin N} {m lv : ℕ} {K Z : Plane} {t : ℝ} (ht : 0 < t)
    (hv : TileVerts (D.tile i) (F.pt ((m : ℝ) + 1) (lv : ℝ)) K Z)
    (hK : K = F.pt ((m : ℝ) + 1) (lv : ℝ) + t • F.e0)
    (hiD : TileVerts (D.tile iD) (F.pt ((m : ℝ) + 1) (lv : ℝ)) (F.pt (m : ℝ) ((lv : ℝ) + 1))
      (F.pt ((m : ℝ) + 1) ((lv : ℝ) + 1))) :
    i ≠ iD := by
  intro h
  subst h
  obtain ⟨k, hk⟩ := hv.vertex_B
  have hx : F.xc K = (m : ℝ) + 1 + t := by rw [hK, F.xc_add_e0, F.xc_pt]
  have hh : F.ht K = (lv : ℝ) := by rw [hK, F.ht_add_e0, F.ht_pt]
  rcases hiD.pts_mem k with h0 | h0 | h0
  · rw [hk] at h0
    have := congrArg F.xc h0
    rw [F.xc_pt] at this; linarith
  · rw [hk] at h0
    have := congrArg F.ht h0
    rw [F.ht_pt] at this; linarith
  · rw [hk] at h0
    have := congrArg F.ht h0
    rw [F.ht_pt] at this; linarith

/-- **The rule `A(m)`**, from the down-tile rule `T(m)` and the vertex figure at `J`. -/
theorem Amain {H m : ℕ} (hB : F.Bnd H) (hT : F.TRule H m) : F.ARule H m := by
  classical
  intro lv hrH hme hG hups i K Z t hv hK ht hdist hup hne
  obtain ⟨iD, hiD⟩ := hT lv hrH hme hG hups
  obtain ⟨iA, hiA⟩ := hups m le_rfl
  obtain ⟨hαβ, hβγ, hαγ, -, -, -⟩ := BandSetup.distinct F.S
  have hHr : (lv : ℝ) + m + 1 ≤ H := by exact_mod_cast hrH
  have hαD : (D.tile iD).localAngle (F.pt ((m : ℝ) + 1) (lv : ℝ)) = α := (F.down_angles hiD).1
  have hγA : (D.tile iA).localAngle (F.pt ((m : ℝ) + 1) (lv : ℝ)) = γ := (F.up_angles hiA).2.1
  -- the angle of `Y` at `J` is `α` or `γ`
  have hY : (D.tile i).localAngle (F.pt ((m : ℝ) + 1) (lv : ℝ)) = α ∨
      (D.tile i).localAngle (F.pt ((m : ℝ) + 1) (lv : ℝ)) = γ := by
    rcases hdist with ha | hb | hc
    · rcases tv_aedge F.S hv ha with h | h
      · exact absurd h.1 hne
      · exact Or.inr h.1
    · rcases tv_bedge F.S hv hb with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rcases tv_cedge F.S hv hc with h | h
      · exact Or.inl h.1
      · exact absurd h.1 hne
  have hiAD : iA ≠ iD := by
    intro h
    rw [h] at hγA
    exact hαγ (hαD.symm.trans hγA)
  have hiYA : i ≠ iA := F.Y_ne_up ht hv hK hiA
  have hiYD : i ≠ iD := F.Y_ne_down ht hv hK hiD
  have hZht : (lv : ℝ) < F.ht Z := by
    have e2 : F.ht Z - (lv : ℝ) = cross F.e0 (Z - F.pt ((m : ℝ) + 1) (lv : ℝ)) / cross F.e0 F.v := by
      have := F.ht_sub Z (F.pt ((m : ℝ) + 1) (lv : ℝ)); rwa [F.ht_pt] at this
    have : 0 < F.ht Z - (lv : ℝ) := by rw [e2]; exact div_pos hup F.hcr
    linarith
  have hnbY : ¬ F.Below (lv : ℝ) i := F.not_below_of_TV hv hZht
  have hnbA : ¬ F.Below (lv : ℝ) iA := F.not_below_of_TV hiA (by rw [F.ht_pt]; linarith)
  have hnbD : ¬ F.Below (lv : ℝ) iD := F.not_below_of_TV hiD (by rw [F.ht_pt]; linarith)
  have cA := cnt_ge_one hγA
  have cD := cnt_ge_one hαD
  rcases Nat.eq_zero_or_pos lv with rfl | hlv
  · -- the base: `J` is a frontier point
    have hx : ((m : ℝ) + 1) < F.lam := by
      have : ((0 : ℕ) : ℝ) + m + 1 ≤ H := hHr
      linarith [hB.1]
    obtain ⟨hfr, hnv⟩ := F.base_front (x := (m : ℝ) + 1) (by positivity) hx
    have hfig := bfig F.S (by simpa using hfr) (by simpa using hnv)
    rcases hY with h | h
    · have := cnt_ge_two hiYD h hαD
      simp only [Nat.cast_zero] at *
      omega
    · have := cnt_ge_two hiYA h hγA
      simp only [Nat.cast_zero] at *
      omega
  · -- an interior point, with the three tiles of the ground below
    obtain ⟨lv0, rfl⟩ : ∃ lv0, lv = lv0 + 1 := ⟨lv - 1, by omega⟩
    obtain ⟨iγ, iβ, iα, hγ, hβ, hα, hbγ, hbβ, hbα⟩ :=
      F.ground_junction (ρ := lv0) (k := m + 1) (x := m + 1) hG (by omega) le_rfl
    have hJc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hcast : (((lv0 + 1 : ℕ)) : ℝ) = (lv0 : ℝ) + 1 := by push_cast; ring
    rw [hJc] at hγ hβ hα
    rw [hcast] at hαD hγA hY
    have hint : F.pt ((m : ℝ) + 1) ((lv0 : ℝ) + 1) ∈ interior D.target.carrier := by
      apply F.pt_interior (by linarith) (by positivity)
      exact (F.latOK hB (by linarith) (by positivity) (by rw [hcast] at hHr; linarith)).2.2
    have hbγ' : F.Below ((lv0 + 1 : ℕ) : ℝ) iγ := hbγ
    have hbα' : F.Below ((lv0 + 1 : ℕ) : ℝ) iα := hbα
    have hne1 : iγ ≠ iA := fun h => hnbA (h ▸ hbγ')
    have hne2 : iγ ≠ i := fun h => hnbY (h ▸ hbγ')
    have hne3 : iα ≠ iD := fun h => hnbD (h ▸ hbα')
    have hne4 : iα ≠ i := fun h => hnbY (h ▸ hbα')
    have hfig := ifig F.S hint
    rcases hY with h | h
    · have c1 := cnt_ge_three hne3 hne4 hiYD.symm hα hαD h
      have c2 := cnt_ge_two hne1 hγ hγA
      omega
    · have c1 := cnt_ge_three hne1 hne2 hiYA.symm hγ hγA h
      have c2 := cnt_ge_two hne3 hα hαD
      omega

/-- **The induction (Lemma A(j))**: for every `m`, the down-tile rule `T(m)` and the rule `A(m)` hold at all levels. -/
theorem AL_main {H : ℕ} (hB : F.Bnd H) : ∀ m, F.TRule H m ∧ F.ARule H m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hT : F.TRule H m := F.Tmain hB (fun i hi => (ih i hi).1) (fun i hi => (ih i hi).2)
    exact ⟨hT, F.Amain hB hT⟩

end AF

end Erdos634.LaczAL

#print axioms Erdos634.LaczAL.AF.AL_main
