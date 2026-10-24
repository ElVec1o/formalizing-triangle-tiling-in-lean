import Erdos634.Draft.LaczFormalDM140Thm42D2

/-! Laczkovich DM 140 Thm 4.2, chunk D3: the three cases and `good_encard_le_six`.  NOTE, UNAUDITED.  Credit: Laczkovich, Beeson-Zhang. Register V22. -/

open Erdos634.Draft.LaczFormal4 (T3 Out)

namespace Erdos634.Draft.LaczFormal.T42A

theorem good_encard_le_six {a0 a1 a2 : ℝ} (hs : a0 + a1 + a2 = Real.pi) (hNC : ¬ (Rat' a0 ∧ Rat' a1 ∧ Rat' a2)) :
    (Good a0 a1 a2).encard ≤ 6 := by
  by_cases hiso : a0 = a1 ∨ a0 = a2 ∨ a1 = a2
  · -- isosceles
    have := good_enc (a0 := a0) (a1 := a1) (a2 := a2) (b1 := 1) (b2 := 1) (b3 := 0) (b4 := 1) (b58 := 1) (b6 := 1) (b7 := 0) (b9 := 0) (b10 := 1) (b11 := 0) (b12 := 0) (b13 := 0) (b14 := 0) (b15 := 0)
      (enc_C1 a0 a1 a2) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_2 hs hNC  h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_3_A hs hNC hiso h1 h2 h3 h4 h)) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_4 hs hNC  h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => by
        rcases h with h | h <;> rcases h' with h' | h'
        · exact inj_5 hs hNC h1 h2 h3 h4 h1' h2' h3' h4' h h'
        · exact (excl_5_8 hs hNC hiso h1 h2 h3 h4 h1' h2' h3' h4' h h').elim
        · exact (excl_5_8 hs hNC hiso h1' h2' h3' h4' h1 h2 h3 h4 h' h).elim
        · exact inj_8 hs hNC h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_6 hs hNC  h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_7_A hs hNC hiso h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_9_A hs hNC hiso h1 h2 h3 h4 h)) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_10 hs hNC  h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_11_A hs hNC hiso h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_12_A hs hNC hiso h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_13_A hs hNC hiso h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_14_A hs hNC hiso h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_15_A hs hNC hiso h1 h2 h3 h4 h))
    exact this.trans (by norm_num)
  · push_neg at hiso
    obtain ⟨n01, n02, n12⟩ := hiso
    by_cases hpi : a0 = Real.pi / 3 ∨ a1 = Real.pi / 3 ∨ a2 = Real.pi / 3
    · -- scalene with an angle pi/3
      have := good_enc (a0 := a0) (a1 := a1) (a2 := a2) (b1 := 1) (b2 := 0) (b3 := 0) (b4 := 0) (b58 := 0) (b6 := 0) (b7 := 0) (b9 := 0) (b10 := 0) (b11 := 0) (b12 := 0) (b13 := 1) (b14 := 1) (b15 := 0)
        (enc_C1 a0 a1 a2) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_2_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_3_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_4_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => h.elim (fun h => empty_5_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h) (fun h => empty_8_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h))) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_6_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_7_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_9_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_10_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_11_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_12_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h)) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_13 hs hNC  h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_one_swap (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_14 hs hNC  h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_15_B hs hNC n01 n02 n12 hpi h1 h2 h3 h4 h))
      exact this.trans (by norm_num)
    · push_neg at hpi
      obtain ⟨p0, p1, p2⟩ := hpi
      have := good_enc (a0 := a0) (a1 := a1) (a2 := a2) (b1 := 1) (b2 := 0) (b3 := 0) (b4 := 0) (b58 := 0) (b6 := 0) (b7 := 1) (b9 := 1) (b10 := 0) (b11 := 1) (b12 := 1) (b13 := 0) (b14 := 0) (b15 := 0)
        (enc_C1 a0 a1 a2) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_2_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_3_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_4_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => h.elim (fun h => empty_5_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h) (fun h => empty_8_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h))) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_6_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h)) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_7_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_9_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_10_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h)) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_11_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_one (fun α β γ α' β' γ' h1 h2 h3 h4 h1' h2' h3' h4' h h' => inj_12_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h1' h2' h3' h4' h h')) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_13_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_14_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h)) (enc_empty (fun α β γ h1 h2 h3 h4 h => empty_15_C hs hNC n01 n02 n12 p0 p1 p2 h1 h2 h3 h4 h))
      exact this.trans (by norm_num)

end Erdos634.Draft.LaczFormal.T42A

#print axioms Erdos634.Draft.LaczFormal.T42A.good_encard_le_six
