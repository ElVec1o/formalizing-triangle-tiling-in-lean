-- Draft/LaczFormalDM140T51d0.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, arithmetic side (A2-A4): integer-level output
--   format `NOut` (the printed conclusion (i)-(vi) of Thm 4.1/5.1 in units pi/n, over Z), its bridge to the real `Out`, and the
--   wrapper `thm51_front2` of the front lemma `thm51_front`, which in the second branch ALSO returns the vertex equation for the
--   second zero column (x' < y'), when P_b = 0 (the print says "x < z" and then renames beta, gamma freely; this equation is what
--   makes that renaming legitimate in Lean).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51a

namespace Erdos634.Draft.LaczFormal4
namespace T51d

/-- `T3` over `Z` (target triple `t` is a permutation of `(x,y,z)`). -/
def T3z (t : Fin 3 → ℤ) (x y z : ℤ) : Prop :=
  (t 0 = x ∧ t 1 = y ∧ t 2 = z) ∨ (t 0 = x ∧ t 1 = z ∧ t 2 = y) ∨ (t 0 = y ∧ t 1 = x ∧ t 2 = z) ∨
  (t 0 = y ∧ t 1 = z ∧ t 2 = x) ∨ (t 0 = z ∧ t 1 = x ∧ t 2 = y) ∨ (t 0 = z ∧ t 1 = y ∧ t 2 = x)

instance (t : Fin 3 → ℤ) (x y z : ℤ) : Decidable (T3z t x y z) := by unfold T3z; infer_instance

/-- The printed conclusion `Out` in units `pi/n`, tile angles `(a,b,c)`, target `t`. -/
def NOut (n a b c : ℤ) (t : Fin 3 → ℤ) : Prop :=
  T3z t a b c ∨
  (2 * c = n ∧ T3z t a a (2 * b)) ∨
  (3 * a = n ∧ T3z t a a a) ∨
  (c = 2 * a ∧ T3z t a a (n - 2 * a)) ∨
  (2 * b = n - 3 * a ∧ 2 * c = n + a ∧
    (T3z t a a (n - 2 * a) ∨ T3z t b b (3 * a) ∨ T3z t a (2 * a) (2 * b) ∨ T3z t a (a + b) (a + b) ∨
     T3z t b (2 * a) (a + b))) ∨
  (3 * c = 2 * n ∧
    (T3z t a a (n - 2 * a) ∨ T3z t a (2 * a) (n - 3 * a) ∨ T3z t a (2 * b) (2 * a + b) ∨
     T3z t a (a + b) (a + 2 * b) ∨ T3z t (2 * a) (2 * b) (a + b) ∨ T3z t (a + b) (a + b) (a + b)))

instance (n a b c : ℤ) (t : Fin 3 → ℤ) : Decidable (NOut n a b c t) := by unfold NOut; infer_instance

/-- `NOut` for some ordering of the tile angles (the print: "with a suitable permutation of alpha, beta, gamma"). -/
def NOutP (n a b c : ℤ) (t : Fin 3 → ℤ) : Prop :=
  NOut n a b c t ∨ NOut n a c b t ∨ NOut n b a c t ∨ NOut n b c a t ∨ NOut n c a b t ∨ NOut n c b a t

instance (n a b c : ℤ) (t : Fin 3 → ℤ) : Decidable (NOutP n a b c t) := by unfold NOutP; infer_instance

theorem t3_cast (ρ : ℝ) (t : Fin 3 → ℤ) (x y z : ℤ) (a0 a1 a2 X Y Z : ℝ)
    (h0 : a0 = t 0 * ρ) (h1 : a1 = t 1 * ρ) (h2 : a2 = t 2 * ρ)
    (hX : X = x * ρ) (hY : Y = y * ρ) (hZ : Z = z * ρ) (h : T3z t x y z) : T3 a0 a1 a2 X Y Z := by
  rcases h with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · exact t3_0 ⟨by rw [h0, hX, e0], by rw [h1, hY, e1], by rw [h2, hZ, e2]⟩
  · exact t3_1 ⟨by rw [h0, hX, e0], by rw [h1, hZ, e1], by rw [h2, hY, e2]⟩
  · exact t3_2 ⟨by rw [h0, hY, e0], by rw [h1, hX, e1], by rw [h2, hZ, e2]⟩
  · exact t3_3 ⟨by rw [h0, hY, e0], by rw [h1, hZ, e1], by rw [h2, hX, e2]⟩
  · exact t3_4 ⟨by rw [h0, hZ, e0], by rw [h1, hX, e1], by rw [h2, hY, e2]⟩
  · exact t3_5 ⟨by rw [h0, hZ, e0], by rw [h1, hY, e1], by rw [h2, hX, e2]⟩

/-- **Bridge `NOut -> Out`.**  Tile angles `a pi/n, b pi/n, c pi/n`, target angles `t_i pi/n`. -/
theorem out_of_nout {n a b c : ℤ} (hn : 0 < n) (t : Fin 3 → ℤ) (α β γ a0 a1 a2 : ℝ)
    (hα : α = a * (Real.pi / n)) (hβ : β = b * (Real.pi / n)) (hγ : γ = c * (Real.pi / n))
    (h0 : a0 = t 0 * (Real.pi / n)) (h1 : a1 = t 1 * (Real.pi / n)) (h2 : a2 = t 2 * (Real.pi / n))
    (h : NOut n a b c t) : Out α β γ a0 a1 a2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set ρ : ℝ := Real.pi / n with hρ
  have hπ : Real.pi = (n : ℝ) * ρ := by rw [hρ]; field_simp
  have T := fun (x y z : ℤ) (X Y Z : ℝ) (hX : X = x * ρ) (hY : Y = y * ρ) (hZ : Z = z * ρ) (hh : T3z t x y z) =>
    t3_cast ρ t x y z a0 a1 a2 X Y Z h0 h1 h2 hX hY hZ hh
  rcases h with h | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e1, e2, h⟩ | ⟨e, h⟩
  · exact out_i (T _ _ _ _ _ _ hα hβ hγ h)
  · have e' : (2 : ℝ) * c = n := by exact_mod_cast e
    have en : (n : ℝ) = 2 * c := by linarith
    refine out_ii (by rw [hγ, hπ, en]; ring) (T _ _ _ _ _ _ hα hα (by rw [hβ]; push_cast; ring) h)
  · have e' : (3 : ℝ) * a = n := by exact_mod_cast e
    have en : (n : ℝ) = 3 * a := by linarith
    exact out_iii (by rw [hα, hπ, en]; ring) (T _ _ _ _ _ _ hα hα hα h)
  · have e' : (c : ℝ) = 2 * a := by exact_mod_cast e
    exact out_iv (by rw [hγ, hα, e']; ring) (T _ _ _ _ _ _ hα hα (by rw [hα, hπ]; push_cast; ring) h)
  · have e1' : (2 : ℝ) * b = n - 3 * a := by exact_mod_cast (by linarith : 2 * b = n - 3 * a)
    have e2' : (2 : ℝ) * c = n + a := by exact_mod_cast e2
    have en1 : (n : ℝ) = 2 * b + 3 * a := by linarith
    have en2 : (n : ℝ) = 2 * c - a := by linarith
    have hb : β = (Real.pi - 3 * α) / 2 := by rw [hβ, hα, hπ, en1]; ring
    have hg : γ = (Real.pi + α) / 2 := by rw [hγ, hα, hπ, en2]; ring
    rcases h with h | h | h | h | h
    · exact out_v1 hb hg (T _ _ _ _ _ _ hα hα (by rw [hα, hπ]; push_cast; ring) h)
    · exact out_v2 hb hg (T _ _ _ _ _ _ hβ hβ (by rw [hα]; push_cast; ring) h)
    · exact out_v3 hb hg (T _ _ _ _ _ _ hα (by rw [hα]; push_cast; ring) (by rw [hβ]; push_cast; ring) h)
    · exact out_v4 hb hg (T _ _ _ _ _ _ hα (by rw [hα, hβ]; push_cast; ring) (by rw [hα, hβ]; push_cast; ring) h)
    · exact out_v5 hb hg (T _ _ _ _ _ _ hβ (by rw [hα]; push_cast; ring) (by rw [hα, hβ]; push_cast; ring) h)
  · have e' : (3 : ℝ) * c = 2 * n := by exact_mod_cast e
    have en : (n : ℝ) = 3 * c / 2 := by linarith
    have hg : γ = 2 * Real.pi / 3 := by rw [hγ, hπ, en]; ring
    rcases h with h | h | h | h | h | h
    · exact out_vi1 hg (T _ _ _ _ _ _ hα hα (by rw [hα, hπ]; push_cast; ring) h)
    · exact out_vi2 hg (T _ _ _ _ _ _ hα (by rw [hα]; push_cast; ring) (by rw [hα, hπ]; push_cast; ring) h)
    · exact out_vi3 hg (T _ _ _ _ _ _ hα (by rw [hβ]; push_cast; ring) (by rw [hα, hβ]; push_cast; ring) h)
    · exact out_vi4 hg (T _ _ _ _ _ _ hα (by rw [hα, hβ]; push_cast; ring) (by rw [hα, hβ]; push_cast; ring) h)
    · exact out_vi5 hg (T _ _ _ _ _ _ (by rw [hα]; push_cast; ring) (by rw [hβ]; push_cast; ring) (by rw [hα, hβ]; push_cast; ring) h)
    · exact out_vi6 hg (T _ _ _ _ _ _ (by rw [hα, hβ]; push_cast; ring) (by rw [hα, hβ]; push_cast; ring) (by rw [hα, hβ]; push_cast; ring) h)

/-- Front lemma, second branch, with the second vertex equation when `P_b = 0` (both `b` and `ℓ` are zero columns). -/
theorem thm51_front2 (m A : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → ℕ)
    (hpos : ∀ l, 0 < m l) (hsum : m 0 + m 1 + m 2 = Real.pi)
    (hA : ∀ i, A i = ∑ l, (c i l : ℝ) * m l) (hAp : ∀ i, 0 < A i) (hAs : A 0 + A 1 + A 2 = Real.pi)
    (hvc : ∀ l l' : Fin 3, ∑ i, c i l' < ∑ i, c i l →
      ∃ (x : Fin 3 → ℕ) (v : ℕ), (v = 1 ∨ v = 2) ∧ x l < x l' ∧ ∑ k, (x k : ℝ) * m k = v * Real.pi) :
    (∃ σ : Equiv.Perm (Fin 3), Out (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2)) ∨
    (∃ a b ℓ : Fin 3, a ≠ b ∧ a ≠ ℓ ∧ b ≠ ℓ ∧ (∀ i, c i ℓ = 0) ∧ (∀ i, 0 < c i a + c i b) ∧
      ∑ i, c i b ≤ ∑ i, c i a ∧ 3 ≤ ∑ i, c i a ∧ ¬ (∑ i, c i a = 3 ∧ ∑ i, c i b = 0) ∧
      ((∑ i, c i a : ℕ) : ℝ) * m a + ((∑ i, c i b : ℕ) : ℝ) * m b = Real.pi ∧
      (∃ x y z v : ℕ, (v = 1 ∨ v = 2) ∧ x < z ∧ (x : ℝ) * m a + y * m b + z * m ℓ = v * Real.pi) ∧
      (∑ i, c i b = 0 → ∃ x y z v : ℕ, (v = 1 ∨ v = 2) ∧ x < y ∧ (x : ℝ) * m a + y * m b + z * m ℓ = v * Real.pi)) := by
  rcases thm51_front m A c hpos hsum hA hAp hAs hvc with h | ⟨a, b, ℓ, hab, hal, hbl, hz, hr, hqp, h3, hnot, hpq, hx⟩
  · exact Or.inl h
  · right
    refine ⟨a, b, ℓ, hab, hal, hbl, hz, hr, hqp, h3, hnot, hpq, hx, ?_⟩
    intro hb0
    have hlt : ∑ i, c i b < ∑ i, c i a := by omega
    obtain ⟨x, v, hv, hxl, hE⟩ := hvc a b hlt
    refine ⟨x a, x b, x ℓ, v, hv, hxl, ?_⟩
    rw [← hE, sum3 (fun k => (x k : ℝ) * m k) a b ℓ hab hal hbl]

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.out_of_nout
#print axioms Erdos634.Draft.LaczFormal4.T51d.thm51_front2
