-- Draft/LaczFormalDM140T51d4.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, "case (4)": a/n = 1/6, p = 6, q = 0 (printed p. 91-92).
--   A4a: the orientation lemma (k = 1 mod 6 gives eta = +1, k = 5 mod 6 gives eta = -1) from the conjugate angle sum 6 a' = n (`conj_cdat`);
--   S7a: min(x,y) = 0 may be assumed (subtract (1,1,1)); conjugate sums are preserved (`red_min`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d3
import Erdos634.Draft.LaczFormalDM140T51c4

namespace Erdos634.Draft.LaczFormal4
namespace T51d

/-- conjugate numerator with the orientation fixed by `k` mod 6 (equations (5) and (6) of the print). -/
def cjk (n k a : ℕ) : ℕ := if k % 6 = 1 then k * a % n else n - k * a % n

theorem sumK_eq (n a b c x y z k : ℕ) :
    T51c.sumK n a b c x y z k = x * cjk n k a + y * cjk n k b + z * cjk n k c := by
  unfold T51c.sumK cjk; split_ifs <;> rfl

def Cdat (n a b c : ℕ) : Prop :=
  ∀ k : ℕ, Nat.Coprime k (2 * n) → 0 < cjk n k a ∧ 0 < cjk n k b ∧ 0 < cjk n k c ∧
    cjk n k a + cjk n k b + cjk n k c = n

def CK (n a b c x y z : ℕ) : Prop :=
  ∀ k : ℕ, Nat.Coprime k (2 * n) →
    (x * cjk n k a + y * cjk n k b + z * cjk n k c = n ∨ x * cjk n k a + y * cjk n k b + z * cjk n k c = 2 * n)

/-- **A4a.**  For `p = 6, q = 0, n = 6a`, the conjugate orientation is determined by `k` mod 6. -/
theorem conj_cdat {n a b c : ℕ} {V : ℕ × ℕ × ℕ → Prop} (ha : 0 < a) (hn6 : n = 6 * a)
    (h : ConjTile n a b c 6 0 V) : Cdat n a b c ∧ ∀ v, V v → CK n a b c v.1 v.2.1 v.2.2 := by
  have key : ∀ k, Nat.Coprime k (2 * n) → ∃ η : Bool, η = decide (k % 6 = 1) ∧
      0 < cj n k a η ∧ 0 < cj n k b η ∧ 0 < cj n k c η ∧ cj n k a η + cj n k b η + cj n k c η = n ∧
      ∀ v, V v → (v.1 * cj n k a η + v.2.1 * cj n k b η + v.2.2 * cj n k c η = n ∨
        v.1 * cj n k a η + v.2.1 * cj n k b η + v.2.2 * cj n k c η = 2 * n) := by
    intro k hk
    obtain ⟨η, h1, h2, h3, h4, h5, h6⟩ := h k hk
    refine ⟨η, ?_, h1, h2, h3, h4, h6⟩
    have hmod : k * a % n = (k % 6) * a := by rw [hn6]; exact Nat.mul_mod_mul_right a k 6
    have hr : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hlt : (k % 6) * a < 6 * a := Nat.mul_lt_mul_of_pos_right hr ha
    cases η
    · simp only [cj, hmod, Bool.false_eq_true, if_false] at h5
      have : (k % 6) * a = 5 * a := by omega
      have : k % 6 = 5 := Nat.eq_of_mul_eq_mul_right ha this
      simp [this]
    · simp only [cj, hmod, if_true] at h5
      have : (k % 6) * a = 1 * a := by omega
      have : k % 6 = 1 := Nat.eq_of_mul_eq_mul_right ha this
      simp [this]
  have hc : ∀ (k : ℕ) (η : Bool), η = decide (k % 6 = 1) → ∀ e, cj n k e η = cjk n k e := by
    intro k η hη e; subst hη; unfold cj cjk; by_cases hk : k % 6 = 1 <;> simp [hk]
  refine ⟨fun k hk => ?_, fun v hv k hk => ?_⟩
  · obtain ⟨η, hη, h1, h2, h3, h4, -⟩ := key k hk
    simp only [hc k η hη] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨η, hη, -, -, -, -, h6⟩ := key k hk
    have := h6 v hv
    simp only [hc k η hη] at this
    exact this

/-- **S7a.**  `min(x,y) = 0` may be assumed: subtract `(1,1,1)` (the print: "we may assume").  Conjugate sums stay in `{n, 2n}`. -/
theorem red_min {n a b c x y z v : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = n)
    (hxz : x < z) (hv : v = 1 ∨ v = 2) (heq : x * a + y * b + z * c = v * n)
    (hP : Cdat n a b c) (hCK : CK n a b c x y z) :
    ∃ x' y' z' v' : ℕ, x' < z' ∧ (x' = 0 ∨ y' = 0) ∧ (v' = 1 ∨ v' = 2) ∧ x' * a + y' * b + z' * c = v' * n ∧
      CK n a b c x' y' z' := by
  by_cases hxy : x = 0 ∨ y = 0
  · exact ⟨x, y, z, v, hxz, hxy, hv, heq, hCK⟩
  push Not at hxy
  obtain ⟨hx0, hy0⟩ := hxy
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  have hz' : 0 < z' := by omega
  have hv2 : v = 2 := by
    rcases hv with rfl | rfl
    · exfalso
      have h1 : z' * c ≥ c := Nat.le_mul_of_pos_left c hz'
      nlinarith [Nat.zero_le (x' * a), Nat.zero_le (y' * b)]
    · rfl
  subst hv2
  have hnew : x' * a + y' * b + z' * c = 1 * n := by
    have h2 := heq
    simp only [add_mul, one_mul] at h2
    omega
  refine ⟨x', y', z', 1, by omega, ?_, Or.inl rfl, hnew, ?_⟩
  · by_contra hh
    push Not at hh
    obtain ⟨hx1, hy1⟩ := hh
    have h1 : x' * a ≥ a := Nat.le_mul_of_pos_left a (by omega)
    have h2 : y' * b ≥ b := Nat.le_mul_of_pos_left b (by omega)
    have h3 : z' * c ≥ 2 * c := Nat.mul_le_mul_right c (by omega)
    omega
  · intro k hk
    obtain ⟨p1, p2, p3, p4⟩ := hP k hk
    have hold := hCK k hk
    have hpos : 0 < z' * cjk n k c := Nat.mul_pos hz' p3
    have e : (x' + 1) * cjk n k a + (y' + 1) * cjk n k b + (z' + 1) * cjk n k c =
        (x' * cjk n k a + y' * cjk n k b + z' * cjk n k c) + n := by
      simp only [add_mul, one_mul]; omega
    rw [e] at hold
    left
    omega

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.conj_cdat
#print axioms Erdos634.Draft.LaczFormal4.T51d.red_min
