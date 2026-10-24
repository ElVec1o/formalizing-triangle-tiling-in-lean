import Erdos634.Draft.LaczPathParityC1

/-!
# Path parity, missing lemma 2: the cyclic fan at an interior vertex is a closed dual walk (NOTE, UNAUDITED)

Credit: Michael Beeson (Lemma 12), Laczkovich (DCG 48 (2012)), Beeson-Zhang.  Formalization debt, not progress on /goal.
From `BeesonFan.interior_fan_spokes` (cyclic list `e`, consecutive tiles share a segment of positive length) we get a list of the
tiles at `V` which is a `ClosedDualWalk` of length `card (AtV D V)`.  Distinctness of cyclically consecutive tiles uses `k >= 2`,
which follows from `wd <= pi` and the angle sum `2 pi`.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.Draft.LaczPathParityB

theorem wd_le_pi' (p q : V2) : wd p q ≤ Real.pi := by
  unfold wd; exact Complex.arg_le_pi _

/-- **Missing lemma 2.**  The tiles at an interior tiling vertex, in cyclic order, form a closed dual walk, of length the number of
tiles at the vertex. -/
theorem fan_closedDualWalk {N : ℕ} (D : Dissection N) (V : Plane) (hV : V ∈ interior D.target.carrier)
    (hvert : ∃ i k, (D.tile i).pts k = V) :
    ∃ w : List (Fin N), ClosedDualWalk D w ∧ w.length = Fintype.card (AtV D V) := by
  obtain ⟨p, q, e, hok, -, -, -, hper, hinj, -, -, hsum, hseg⟩ := interior_fan_spokes D V hV hvert
  obtain ⟨i0, k0, hk0⟩ := hvert
  set k := Fintype.card (AtV D V) with hk
  haveI : Nonempty (AtV D V) := ⟨⟨i0, hk0 ▸ subset_convexHull ℝ _ ⟨k0, rfl⟩⟩⟩
  have hk0' : 0 < k := Fintype.card_pos
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have h1 : k = 1 := by omega
    obtain ⟨s, hs⟩ := Fintype.card_eq_one_iff.mp h1
    have : ∑ t, wd (p t) (q t) = wd (p s) (q s) := by
      rw [Finset.sum_eq_single s (fun t _ ht => absurd (hs t) ht) (fun h => absurd (Finset.mem_univ s) h)]
    have hle := wd_le_pi' (p s) (q s)
    have := Real.pi_pos
    linarith
  have hadj : ∀ n, DualAdj D (e n).1 (e (n + 1)).1 := by
    intro n
    obtain ⟨ε, hε, hne, hsub⟩ := hseg n
    refine ⟨?_, V, ptOf V (q (e n)) ε, hne.symm, hsub⟩
    -- e n ≠ e (n+1): reduce both indices mod k
    intro heq
    have h1 : (e n).1 = (e (n + 1)).1 := heq
    have h2 : e n = e (n + 1) := Subtype.ext h1
    have emod : ∀ j, e j = e (j % k) := fun j => e_mod e hper hk0' j
    rw [emod n, emod (n + 1)] at h2
    have hn : n % k < k := Nat.mod_lt _ hk0'
    have hn1 : (n + 1) % k < k := Nat.mod_lt _ hk0'
    have := hinj hn hn1 h2
    -- n % k = (n+1) % k impossible for k ≥ 2
    rcases Nat.lt_or_ge (n % k + 1) k with hlt | hge
    · have : (n + 1) % k = n % k + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]; exact Nat.mod_eq_of_lt hlt
      omega
    · have : (n + 1) % k = 0 := by
        have : n % k + 1 = k := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]; simp [this]
      omega
  refine ⟨List.ofFn (fun j : Fin k => (e j).1), ⟨?_, ?_⟩, by simp⟩
  · intro h; have := congrArg List.length h; simp at this; omega
  · intro j hj
    have hjk : j < k := by simpa using hj
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hmod : (j + 1) % (List.ofFn (fun j : Fin k => (e j).1)).length = (j + 1) % k := by simp
    have hlt : (j + 1) % k < k := Nat.mod_lt _ hk0'
    have hidx : (e ((j + 1) % k)).1 = (e (j + 1)).1 := by rw [e_mod e hper hk0' (j + 1)]
    simp only [List.length_ofFn] at *
    simp [hidx]
    exact hadj j

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.fan_closedDualWalk
