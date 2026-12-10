import Erdos634.Draft.Wk72A

/-!
# Wk72B: polynomials over an `Alg` (big-endian lists), evaluation, addition, product, reduction modulo a monic relation, interval Horner

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (the numbers that need the layer); the layer itself is generic.
A polynomial `a_m θ^m + ... + a_0` is the list `[a_m, ..., a_0]` of elements of `A.S` (big-endian).  `evB θ` is its real value.
`padd`, `pmul`, `reduceF` (division by the relation `θ^d = Σ r_i θ^i`, `rBE = [r_{d-1}, ..., r_0]`) all preserve `evB` (given the relation), `ivH` is a sound Horner enclosure.
-/

namespace Erdos634.Draft.Wk72

namespace PE

variable (A : Alg)

/-- real value of a big-endian polynomial -/
noncomputable def evB (θ : ℝ) : List A.S → ℝ
  | [] => 0
  | a :: l => A.ev a * θ ^ l.length + evB θ l

def zipAdd : List A.S → List A.S → List A.S
  | a :: l, b :: m => A.add a b :: zipAdd l m
  | l, [] => l
  | [], m => m

/-- tail-aligned (true polynomial) addition -/
def padd (p q : List A.S) : List A.S :=
  let n := max p.length q.length
  zipAdd A (List.replicate (n - p.length) A.zero ++ p) (List.replicate (n - q.length) A.zero ++ q)

def pscale (a : A.S) (p : List A.S) : List A.S := p.map (A.mul a)

/-- multiplication by `θ^k` -/
def shiftP (k : ℕ) (p : List A.S) : List A.S := p ++ List.replicate k A.zero

def pmul : List A.S → List A.S → List A.S
  | [], _ => []
  | a :: p, q => padd A (shiftP A p.length (pscale A a q)) (pmul p q)

/-- one step of division by the monic relation `θ^d = Σ r_i θ^i` (`rBE` big-endian, `d = rBE.length`) -/
def reduceF (rBE : List A.S) : ℕ → List A.S → List A.S
  | 0, p => p
  | _ + 1, [] => []
  | fuel + 1, q :: rest =>
    if rBE.length ≤ rest.length then
      reduceF rBE fuel (padd A rest (shiftP A (rest.length - rBE.length) (pscale A q rBE)))
    else q :: rest

def isZeroL (p : List A.S) : Bool := p.all A.isZero

/-- real Horner evaluation -/
noncomputable def evH (θ : ℝ) : ℝ → List A.S → ℝ
  | acc, [] => acc
  | acc, a :: l => evH θ (acc * θ + A.ev a) l

/-- interval Horner -/
def ivH (θi : IV) : IV → List A.S → IV
  | acc, [] => acc
  | acc, a :: l => ivH θi (ivAdd (ivMul acc θi) (A.iv a)) l

variable {A}

theorem evB_replicate_zero (θ : ℝ) (k : ℕ) : evB A θ (List.replicate k A.zero) = 0 := by
  induction k with
  | zero => simp [evB]
  | succ k ih => simp [List.replicate_succ, evB, ih, A.ev_zero]

theorem evB_append_replicate (θ : ℝ) (p : List A.S) (k : ℕ) :
    evB A θ (p ++ List.replicate k A.zero) = evB A θ p * θ ^ k := by
  induction p with
  | nil => simp [evB, evB_replicate_zero]
  | cons a l ih =>
    simp only [List.cons_append, evB, List.length_append, List.length_replicate, ih]
    ring

theorem evB_replicate_append (θ : ℝ) (k : ℕ) (p : List A.S) :
    evB A θ (List.replicate k A.zero ++ p) = evB A θ p := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, evB, ih, A.ev_zero]

theorem length_zipAdd (p q : List A.S) (h : p.length = q.length) : (zipAdd A p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [zipAdd]
  | cons a l ih =>
    cases q with
    | nil => simp at h
    | cons b m =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [zipAdd, ih m h]

theorem evB_zipAdd (θ : ℝ) (p q : List A.S) (h : p.length = q.length) :
    evB A θ (zipAdd A p q) = evB A θ p + evB A θ q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [zipAdd, evB]
  | cons a l ih =>
    cases q with
    | nil => simp at h
    | cons b m =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [zipAdd, evB, List.length_cons, length_zipAdd l m h, ih m h, A.ev_add, h]
      ring

theorem evB_padd (θ : ℝ) (p q : List A.S) : evB A θ (padd A p q) = evB A θ p + evB A θ q := by
  unfold padd
  simp only
  have h1 : (List.replicate (max p.length q.length - p.length) A.zero ++ p).length = max p.length q.length := by
    simp only [List.length_append, List.length_replicate]
    exact Nat.sub_add_cancel (le_max_left _ _)
  have h2 : (List.replicate (max p.length q.length - q.length) A.zero ++ q).length = max p.length q.length := by
    simp only [List.length_append, List.length_replicate]
    exact Nat.sub_add_cancel (le_max_right _ _)
  rw [evB_zipAdd θ _ _ (h1.trans h2.symm), evB_replicate_append, evB_replicate_append]

theorem evB_pscale (θ : ℝ) (a : A.S) (p : List A.S) : evB A θ (pscale A a p) = A.ev a * evB A θ p := by
  induction p with
  | nil => simp [pscale, evB]
  | cons b l ih =>
    simp only [pscale, List.map_cons, evB, List.length_map, A.ev_mul] at ih ⊢
    rw [ih]; ring

theorem evB_shiftP (θ : ℝ) (k : ℕ) (p : List A.S) : evB A θ (shiftP A k p) = evB A θ p * θ ^ k :=
  evB_append_replicate θ p k

theorem evB_pmul (θ : ℝ) (p q : List A.S) : evB A θ (pmul A p q) = evB A θ p * evB A θ q := by
  induction p with
  | nil => simp [pmul, evB]
  | cons a p ih =>
    simp only [pmul, evB_padd, evB_shiftP, evB_pscale, ih, evB]
    ring

theorem evB_step (θ : ℝ) (rBE : List A.S) (hrel : evB A θ rBE = θ ^ rBE.length) (q : A.S) (rest : List A.S)
    (h : rBE.length ≤ rest.length) :
    evB A θ (padd A rest (shiftP A (rest.length - rBE.length) (pscale A q rBE))) = evB A θ (q :: rest) := by
  rw [evB_padd, evB_shiftP, evB_pscale, hrel]
  have hp : θ ^ rest.length = θ ^ rBE.length * θ ^ (rest.length - rBE.length) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  simp only [evB]
  rw [hp]
  ring

theorem evB_reduceF (θ : ℝ) (rBE : List A.S) (hrel : evB A θ rBE = θ ^ rBE.length) (fuel : ℕ) (p : List A.S) :
    evB A θ (reduceF A rBE fuel p) = evB A θ p := by
  induction fuel generalizing p with
  | zero => simp [reduceF]
  | succ fuel ih =>
    cases p with
    | nil => simp [reduceF]
    | cons q rest =>
      unfold reduceF
      split_ifs with h
      · rw [ih, evB_step θ rBE hrel q rest h]
      · rfl

theorem evB_neg (θ : ℝ) (p : List A.S) : evB A θ (p.map A.neg) = - evB A θ p := by
  induction p with
  | nil => simp [evB]
  | cons a l ih =>
    simp only [List.map_cons, evB, List.length_map, A.ev_neg, ih]
    ring

theorem isZeroL_sound (θ : ℝ) {p : List A.S} (h : isZeroL A p = true) : evB A θ p = 0 := by
  induction p with
  | nil => simp [evB]
  | cons a l ih =>
    unfold isZeroL at h
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 := A.isZero_sound a h.1
    have h2 := ih (by unfold isZeroL; exact h.2)
    simp [evB, h1, h2]

theorem evH_eq (θ : ℝ) (l : List A.S) (acc : ℝ) : evH A θ acc l = acc * θ ^ l.length + evB A θ l := by
  induction l generalizing acc with
  | nil => simp [evH, evB]
  | cons a l ih =>
    simp only [evH, ih, List.length_cons, evB]
    ring

theorem ivH_sound {θ : ℝ} {θi : IV} (hθ : InIV θi θ) (l : List A.S) {acc : IV} {x : ℝ} (hx : InIV acc x) :
    InIV (ivH A θi acc l) (evH A θ x l) := by
  induction l generalizing acc x with
  | nil => exact hx
  | cons a l ih =>
    exact ih (ivAdd_sound (ivMul_sound hx hθ) (A.iv_sound a))

end PE

end Erdos634.Draft.Wk72
