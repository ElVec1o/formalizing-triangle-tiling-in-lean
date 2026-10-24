-- Draft/AllLaczCoverage4.lean -- aggregator for the 2026-10-22 THIRD-LANE Laczkovich additions (DM 140 Thm 4.1 for similar pieces; DCG 19 Lemmas 9, 11, 12, 13 and Thm 4 for convex polygons):
--   4a  SimRD (pieces with the model's angles, any sizes), vertex-angle layer, stile_identity     4b  cramer_rat, vtx_analysis      4c  T3/Out (printed (i)-(vi)), row classification (GENERATED)
--   4d  core, arith41                                                                      4e  thm41_sim, thm41_witness
--   4f  MSys (minimal system framework), replace, min_zero                                 4g  arith_lt, core11             4h  lemma11
--   4i  Den/TriDen tools, delete_fail, exists_row_pos                                      4j  lemma12_A_core               4k  repl_contra, lemma12_A
--   4l  lemma12_B_I   4m  lemma12_B_II, lemma12_B                                          4n  lemma12 (+ Cramer)
--   4o  counting tools, p32   4p  lemma13_a   4q  D3_perm   4r  lemma13_b                 4s  lemma13
--   4z  irregular_witness, thm4_witness (an irregular dissection exists: ladder D_i of an equilateral tile)
--   4t  min_zero_corner, exists_min   4u  exists_detpair   4v  Phi/VecF   4w  lemma9      4x  witnesses (Lemma 11, Lemma 9)   4y  tiling_to_msys, thm4_convex
-- NOT in All (memory).  NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995); DCG 19 (1998)), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4a
import Erdos634.Draft.LaczFormal4b
import Erdos634.Draft.LaczFormal4c
import Erdos634.Draft.LaczFormal4d
import Erdos634.Draft.LaczFormal4e
import Erdos634.Draft.LaczFormal4f
import Erdos634.Draft.LaczFormal4g
import Erdos634.Draft.LaczFormal4h
import Erdos634.Draft.LaczFormal4i
import Erdos634.Draft.LaczFormal4j
import Erdos634.Draft.LaczFormal4k
import Erdos634.Draft.LaczFormal4l
import Erdos634.Draft.LaczFormal4m
import Erdos634.Draft.LaczFormal4n
import Erdos634.Draft.LaczFormal4o
import Erdos634.Draft.LaczFormal4p
import Erdos634.Draft.LaczFormal4q
import Erdos634.Draft.LaczFormal4r
import Erdos634.Draft.LaczFormal4s
import Erdos634.Draft.LaczFormal4t
import Erdos634.Draft.LaczFormal4u
import Erdos634.Draft.LaczFormal4v
import Erdos634.Draft.LaczFormal4w
import Erdos634.Draft.LaczFormal4x
import Erdos634.Draft.LaczFormal4y
import Erdos634.Draft.LaczFormal4z
