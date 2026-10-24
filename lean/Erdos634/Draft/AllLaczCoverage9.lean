-- Draft/AllLaczCoverage9.lean -- aggregator for blocker B5 (Laczkovich, Combinatorica 10 (1990), Theorem 23 / Lemma 22, congruent tiles):
--   23A  quarter_frac_lemma (number theory, p.297 (23)-(24), no Bertrand)
--   23B  Lemma 8: cot(a pi/n) in Q(zeta_4n), psiHom / exists_cot_hom (real conjugate embedding, m = 1 mod 4)
--   23C  rational_of_vertex_eqs (arithmetic core of Lemma 22 for a rectangle), cross_rational
--   23D  local area of Rect meets ball (rect_local)
--   23E  angle sums at points of a rectangle dissection (sum_localAngle_rect)
--   23F  vertex data: total_cnt, vertex_sum_mem, origin_vertex
--   23G  lemma22_labelled: angles of a triangle tiling a rectangle are right or rational multiples of pi
--   23H  Lemma 6: lcot of a corner angle = dot/|cross|
--   23I  lcot_conj, angleAt_mem, angle_eq_of_lcot_eq
--   23J  conj_rect_full: the conjugate tiles cover the conjugate rectangle
--   23K  mirrorR, lcot_conj_s;  23L  exists_common_den, conj_angle_formula;  23M  conj_signed, cnt_transport
--   23N  rat_angles (Lemma 22, congruent), common_det;  23O  conj_data (the geometry/arithmetic interface)
--   23P  L14q, stepI_core (finite case analysis (26)-(27), rational norm_num);  23Q  stepI;  23R  exists_two, quarter_A, theta_l0
--   23S  exists_adm, rem_pos, two_rem_ne, conj_form;  23T  Fam, count_contra (29), excl_generic, special_generic
--   23U  thm23_arith (all arithmetic of Thm 23);  23V  thm23_unit, thm23_congruent (Theorem 23, congruent tiles), witness
--   23W  coords_S (Thm 2 for a rectangle, tiles related only within a tile);  23X  conj_rect_full_S (varying areas)
--   23Y  SimilarRegionDissection, sign_uniform, conj_signed_S;  23Z  conj_data_S;  23ZA  thm23_similar (full Theorem 23)
--   23WitA  non-vacuity of the T4pi disjunct: (pi/6,pi/6,2pi/3) tiles the sqrt3 x 1 rectangle by 8 similar tiles (Laczkovich 1990 Fig. 8); thm23_similar returns T4pi
-- NOT in All (memory).  NOTE, UNAUDITED.  Credit: Laczkovich (Combinatorica 10 (1990); DCG 48 (2012)), Beeson-Zhang.
import Erdos634.Draft.LaczFormal23A
import Erdos634.Draft.LaczFormal23B
import Erdos634.Draft.LaczFormal23C
import Erdos634.Draft.LaczFormal23D
import Erdos634.Draft.LaczFormal23E
import Erdos634.Draft.LaczFormal23F
import Erdos634.Draft.LaczFormal23G
import Erdos634.Draft.LaczFormal23H
import Erdos634.Draft.LaczFormal23I
import Erdos634.Draft.LaczFormal23J
import Erdos634.Draft.LaczFormal23K
import Erdos634.Draft.LaczFormal23L
import Erdos634.Draft.LaczFormal23M
import Erdos634.Draft.LaczFormal23N
import Erdos634.Draft.LaczFormal23O
import Erdos634.Draft.LaczFormal23P
import Erdos634.Draft.LaczFormal23Q
import Erdos634.Draft.LaczFormal23R
import Erdos634.Draft.LaczFormal23S
import Erdos634.Draft.LaczFormal23T
import Erdos634.Draft.LaczFormal23U
import Erdos634.Draft.LaczFormal23V
import Erdos634.Draft.LaczFormal23W
import Erdos634.Draft.LaczFormal23X
import Erdos634.Draft.LaczFormal23Y
import Erdos634.Draft.LaczFormal23Z
import Erdos634.Draft.LaczFormal23ZA
import Erdos634.Draft.LaczFormal23WitA
