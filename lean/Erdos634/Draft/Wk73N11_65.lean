import Erdos634.Draft.Wk73N11_64

/-!
# Wk73N11_65: exact corner tests (`vtxOKxk`), one corner per theorem for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxik11_65_0 : vtxOKxk ctx11 (pd11 ⟨65, by norm_num⟩) (Wf11 ⟨65, by norm_num⟩) ⟨0, by norm_num⟩ = true := by decide +kernel

theorem vtxik11_65_1 : vtxOKxk ctx11 (pd11 ⟨65, by norm_num⟩) (Wf11 ⟨65, by norm_num⟩) ⟨1, by norm_num⟩ = true := by decide +kernel

theorem vtxik11_65_2 : vtxOKxk ctx11 (pd11 ⟨65, by norm_num⟩) (Wf11 ⟨65, by norm_num⟩) ⟨2, by norm_num⟩ = true := by decide +kernel

theorem vtxik11_65_3 : vtxOKxk ctx11 (pd11 ⟨65, by norm_num⟩) (Wf11 ⟨65, by norm_num⟩) ⟨3, by norm_num⟩ = true := by decide +kernel

theorem vtxrow11_65 : vtxP11 65 = true := by
  unfold vtxP11
  rw [dif_pos (show (65 : ℕ) < 66 by norm_num)]
  rw [List.all_eq_true]
  intro k _
  rcases k with ⟨k, hk⟩
  interval_cases k
  · exact vtxik11_65_0
  · exact vtxik11_65_1
  · exact vtxik11_65_2
  · exact vtxik11_65_3

end Erdos634.Draft.Wk73
