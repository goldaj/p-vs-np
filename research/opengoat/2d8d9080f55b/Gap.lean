import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/- The cubic moment condition kills integer weights annihilating the 64 low monomials.
   Each gap certificate below gives such a list with strictly positive weighted sum.
   The discrete conclusions use only the given powers of two. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

namespace CubeGap

structure Data (x : ℕ → ℤ) : Prop where
  test : (∀ w : List (ℤ × ℕ), (∀ j ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56,64,65,66,67,68,69,70,72,73,74,76,80,81,82,84,88,96,97,98,100,104,112], (w.map (fun p => if j &&& p.2 = j then p.1 else 0)).sum = 0) → (w.map (fun p => p.1 * x p.2)).sum = 0)
  le1 : x 111 ≤ x 123
  le2 : x 123 ≤ x 125
  b0 : 1 ≤ x 0 ∧ x 0 ≤ 1
  b1 : (-1) ≤ x 1 ∧ x 1 ≤ 1
  b2 : (-1) ≤ x 2 ∧ x 2 ≤ 1
  b3 : (-2) ≤ x 3 ∧ x 3 ≤ 2
  b4 : (-1) ≤ x 4 ∧ x 4 ≤ 1
  b5 : (-2) ≤ x 5 ∧ x 5 ≤ 2
  b6 : (-2) ≤ x 6 ∧ x 6 ≤ 2
  b7 : (-4) ≤ x 7 ∧ x 7 ≤ 4
  b8 : (-1) ≤ x 8 ∧ x 8 ≤ 1
  b9 : (-2) ≤ x 9 ∧ x 9 ≤ 2
  b10 : (-2) ≤ x 10 ∧ x 10 ≤ 2
  b11 : (-4) ≤ x 11 ∧ x 11 ≤ 4
  b12 : (-2) ≤ x 12 ∧ x 12 ≤ 2
  b13 : (-4) ≤ x 13 ∧ x 13 ≤ 4
  b14 : (-4) ≤ x 14 ∧ x 14 ≤ 4
  b16 : (-1) ≤ x 16 ∧ x 16 ≤ 1
  b17 : (-2) ≤ x 17 ∧ x 17 ≤ 2
  b18 : (-2) ≤ x 18 ∧ x 18 ≤ 2
  b19 : (-4) ≤ x 19 ∧ x 19 ≤ 4
  b20 : (-2) ≤ x 20 ∧ x 20 ≤ 2
  b21 : (-4) ≤ x 21 ∧ x 21 ≤ 4
  b22 : (-4) ≤ x 22 ∧ x 22 ≤ 4
  b24 : (-2) ≤ x 24 ∧ x 24 ≤ 2
  b25 : (-4) ≤ x 25 ∧ x 25 ≤ 4
  b27 : (-8) ≤ x 27 ∧ x 27 ≤ 8
  b29 : (-16) ≤ x 29 ∧ x 29 ≤ (-16)
  b30 : (-8) ≤ x 30 ∧ x 30 ≤ 8
  b31 : (-16) ≤ x 31 ∧ x 31 ≤ 4
  b32 : (-1) ≤ x 32 ∧ x 32 ≤ 1
  b33 : (-2) ≤ x 33 ∧ x 33 ≤ 2
  b34 : (-2) ≤ x 34 ∧ x 34 ≤ 2
  b36 : (-2) ≤ x 36 ∧ x 36 ≤ 2
  b37 : (-4) ≤ x 37 ∧ x 37 ≤ 4
  b38 : (-4) ≤ x 38 ∧ x 38 ≤ 4
  b39 : 16 ≤ x 39 ∧ x 39 ≤ 16
  b40 : (-2) ≤ x 40 ∧ x 40 ≤ 2
  b41 : (-4) ≤ x 41 ∧ x 41 ≤ 4
  b42 : (-4) ≤ x 42 ∧ x 42 ≤ 4
  b44 : (-4) ≤ x 44 ∧ x 44 ≤ 4
  b47 : (-4) ≤ x 47 ∧ x 47 ≤ 16
  b48 : (-2) ≤ x 48 ∧ x 48 ≤ 2
  b49 : (-4) ≤ x 49 ∧ x 49 ≤ 4
  b50 : (-4) ≤ x 50 ∧ x 50 ≤ 4
  b52 : (-4) ≤ x 52 ∧ x 52 ≤ 4
  b55 : 2 ≤ x 55 ∧ x 55 ≤ 16
  b56 : (-4) ≤ x 56 ∧ x 56 ≤ 4
  b57 : (-8) ≤ x 57 ∧ x 57 ≤ 4
  b58 : (-16) ≤ x 58 ∧ x 58 ≤ (-16)
  b62 : (-16) ≤ x 62 ∧ x 62 ≤ 4
  b63 : (-16) ≤ x 63 ∧ x 63 ≤ 4
  b64 : (-1) ≤ x 64 ∧ x 64 ≤ 1
  b65 : (-2) ≤ x 65 ∧ x 65 ≤ 2
  b66 : (-2) ≤ x 66 ∧ x 66 ≤ 2
  b68 : (-2) ≤ x 68 ∧ x 68 ≤ 2
  b69 : (-4) ≤ x 69 ∧ x 69 ≤ 4
  b70 : (-4) ≤ x 70 ∧ x 70 ≤ 4
  b72 : (-2) ≤ x 72 ∧ x 72 ≤ 2
  b73 : (-4) ≤ x 73 ∧ x 73 ≤ 4
  b74 : (-4) ≤ x 74 ∧ x 74 ≤ 4
  b76 : (-4) ≤ x 76 ∧ x 76 ≤ 4
  b77 : (-8) ≤ x 77 ∧ x 77 ≤ 4
  b78 : (-16) ≤ x 78 ∧ x 78 ≤ (-16)
  b79 : (-16) ≤ x 79 ∧ x 79 ≤ 4
  b80 : (-2) ≤ x 80 ∧ x 80 ≤ 2
  b81 : (-4) ≤ x 81 ∧ x 81 ≤ 4
  b82 : (-4) ≤ x 82 ∧ x 82 ≤ 4
  b83 : 16 ≤ x 83 ∧ x 83 ≤ 16
  b84 : (-4) ≤ x 84 ∧ x 84 ≤ 4
  b87 : 2 ≤ x 87 ∧ x 87 ≤ 16
  b88 : (-4) ≤ x 88 ∧ x 88 ≤ 4
  b90 : (-8) ≤ x 90 ∧ x 90 ≤ 8
  b92 : (-8) ≤ x 92 ∧ x 92 ≤ 8
  b94 : (-16) ≤ x 94 ∧ x 94 ≤ 4
  b96 : (-2) ≤ x 96 ∧ x 96 ≤ 2
  b97 : (-4) ≤ x 97 ∧ x 97 ≤ 4
  b98 : (-4) ≤ x 98 ∧ x 98 ≤ 4
  b100 : (-4) ≤ x 100 ∧ x 100 ≤ 4
  b103 : 2 ≤ x 103 ∧ x 103 ≤ 16
  b104 : (-4) ≤ x 104 ∧ x 104 ≤ 4
  b105 : 16 ≤ x 105 ∧ x 105 ≤ 16
  b106 : (-8) ≤ x 106 ∧ x 106 ≤ 4
  b109 : (-2) ≤ x 109 ∧ x 109 ≤ 16
  b110 : (-16) ≤ x 110 ∧ x 110 ≤ 4
  b111 : (-8) ≤ x 111 ∧ x 111 ≤ 16
  b112 : (-4) ≤ x 112 ∧ x 112 ≤ 4
  b115 : 4 ≤ x 115 ∧ x 115 ≤ 16
  b116 : 16 ≤ x 116 ∧ x 116 ≤ 16
  b117 : 8 ≤ x 117 ∧ x 117 ≤ 16
  b118 : 2 ≤ x 118 ∧ x 118 ≤ 16
  b119 : 32 ≤ x 119 ∧ x 119 ≤ 32
  b121 : (-2) ≤ x 121 ∧ x 121 ≤ 16
  b123 : (-4) ≤ x 123 ∧ x 123 ≤ 16
  b125 : (-4) ≤ x 125 ∧ x 125 ≤ 16
  b127 : (-8) ≤ x 127 ∧ x 127 ≤ 16


theorem collect (x : ℕ → ℤ) : x 0 = 1 → (∀ i : Fin 128, i.val ≠ 0 → i.val ∉ [116,105,83,39,78,29,58] → x i.val ∈ (List.range (Finset.univ.filter (fun j : Fin 7 => i.val.testBit j.val)).card).flatMap (fun k => [(2:ℤ)^k,-2^k])) → (∀ w : List (ℤ × ℕ), (∀ j ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56,64,65,66,67,68,69,70,72,73,74,76,80,81,82,84,88,96,97,98,100,104,112], (w.map (fun p => if j &&& p.2 = j then p.1 else 0)).sum = 0) → (w.map (fun p => p.1 * x p.2)).sum = 0) → [x 116,x 105,x 83,x 39,x 78,x 29,x 58] ∈ [[16,16,16,16,-16,-16,-16]] → x 111 ≤ x 123 → x 123 ≤ x 125 → (∀ p : ℕ × ℤ, p ∈ [(23,-4),(47,-4),(54,-4),(55,2),(63,-16),(86,-4),(87,2),(91,-4),(95,-16),(103,2),(107,-2),(109,-2),(111,-8),(115,4),(117,8),(118,2),(119,32),(121,-2),(123,-4),(124,-4),(125,-4),(126,-16),(127,-8)] → p.2 ≤ x p.1) → (∀ p : ℕ × ℤ, p ∈ [(31,4),(57,4),(59,4),(61,4),(62,4),(63,4),(77,4),(79,4),(93,4),(94,4),(95,4),(106,4),(110,4),(111,16),(122,4),(123,16),(125,16),(126,4),(127,16)] → x p.1 ≤ p.2) → Data x := by
  intro h0 dom test code le1 le2 lower upper
  simp only [List.mem_singleton, List.cons.injEq, and_true] at code
  constructor
  · exact test
  · exact le1
  · exact le2
  · omega
  · have d := dom 1 (by decide) (by decide)
    change x 1 ∈ [1,-1] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 2 (by decide) (by decide)
    change x 2 ∈ [1,-1] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 3 (by decide) (by decide)
    change x 3 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 4 (by decide) (by decide)
    change x 4 ∈ [1,-1] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 5 (by decide) (by decide)
    change x 5 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 6 (by decide) (by decide)
    change x 6 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 7 (by decide) (by decide)
    change x 7 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 8 (by decide) (by decide)
    change x 8 ∈ [1,-1] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 9 (by decide) (by decide)
    change x 9 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 10 (by decide) (by decide)
    change x 10 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 11 (by decide) (by decide)
    change x 11 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 12 (by decide) (by decide)
    change x 12 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 13 (by decide) (by decide)
    change x 13 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 14 (by decide) (by decide)
    change x 14 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 16 (by decide) (by decide)
    change x 16 ∈ [1,-1] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 17 (by decide) (by decide)
    change x 17 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 18 (by decide) (by decide)
    change x 18 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 19 (by decide) (by decide)
    change x 19 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 20 (by decide) (by decide)
    change x 20 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 21 (by decide) (by decide)
    change x 21 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 22 (by decide) (by decide)
    change x 22 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 24 (by decide) (by decide)
    change x 24 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 25 (by decide) (by decide)
    change x 25 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 27 (by decide) (by decide)
    change x 27 ∈ [1,-1,2,-2,4,-4,8,-8] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · omega
  · have d := dom 30 (by decide) (by decide)
    change x 30 ∈ [1,-1,2,-2,4,-4,8,-8] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 31 (by decide) (by decide)
    change x 31 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have hi : x 31 ≤ 4 := upper (31, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 32 (by decide) (by decide)
    change x 32 ∈ [1,-1] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 33 (by decide) (by decide)
    change x 33 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 34 (by decide) (by decide)
    change x 34 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 36 (by decide) (by decide)
    change x 36 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 37 (by decide) (by decide)
    change x 37 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 38 (by decide) (by decide)
    change x 38 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · omega
  · have d := dom 40 (by decide) (by decide)
    change x 40 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 41 (by decide) (by decide)
    change x 41 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 42 (by decide) (by decide)
    change x 42 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 44 (by decide) (by decide)
    change x 44 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 47 (by decide) (by decide)
    change x 47 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have lo : (-4) ≤ x 47 := lower (47, (-4)) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 48 (by decide) (by decide)
    change x 48 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 49 (by decide) (by decide)
    change x 49 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 50 (by decide) (by decide)
    change x 50 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 52 (by decide) (by decide)
    change x 52 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 55 (by decide) (by decide)
    change x 55 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have lo : 2 ≤ x 55 := lower (55, 2) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 56 (by decide) (by decide)
    change x 56 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 57 (by decide) (by decide)
    change x 57 ∈ [1,-1,2,-2,4,-4,8,-8] at d
    have hi : x 57 ≤ 4 := upper (57, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · omega
  · have d := dom 62 (by decide) (by decide)
    change x 62 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have hi : x 62 ≤ 4 := upper (62, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 63 (by decide) (by decide)
    change x 63 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32] at d
    have lo : (-16) ≤ x 63 := lower (63, (-16)) (by decide)
    have hi : x 63 ≤ 4 := upper (63, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 64 (by decide) (by decide)
    change x 64 ∈ [1,-1] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 65 (by decide) (by decide)
    change x 65 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 66 (by decide) (by decide)
    change x 66 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 68 (by decide) (by decide)
    change x 68 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 69 (by decide) (by decide)
    change x 69 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 70 (by decide) (by decide)
    change x 70 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 72 (by decide) (by decide)
    change x 72 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 73 (by decide) (by decide)
    change x 73 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 74 (by decide) (by decide)
    change x 74 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 76 (by decide) (by decide)
    change x 76 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 77 (by decide) (by decide)
    change x 77 ∈ [1,-1,2,-2,4,-4,8,-8] at d
    have hi : x 77 ≤ 4 := upper (77, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · omega
  · have d := dom 79 (by decide) (by decide)
    change x 79 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have hi : x 79 ≤ 4 := upper (79, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 80 (by decide) (by decide)
    change x 80 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 81 (by decide) (by decide)
    change x 81 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 82 (by decide) (by decide)
    change x 82 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · omega
  · have d := dom 84 (by decide) (by decide)
    change x 84 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 87 (by decide) (by decide)
    change x 87 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have lo : 2 ≤ x 87 := lower (87, 2) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 88 (by decide) (by decide)
    change x 88 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 90 (by decide) (by decide)
    change x 90 ∈ [1,-1,2,-2,4,-4,8,-8] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 92 (by decide) (by decide)
    change x 92 ∈ [1,-1,2,-2,4,-4,8,-8] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 94 (by decide) (by decide)
    change x 94 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have hi : x 94 ≤ 4 := upper (94, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 96 (by decide) (by decide)
    change x 96 ∈ [1,-1,2,-2] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 97 (by decide) (by decide)
    change x 97 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 98 (by decide) (by decide)
    change x 98 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 100 (by decide) (by decide)
    change x 100 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 103 (by decide) (by decide)
    change x 103 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have lo : 2 ≤ x 103 := lower (103, 2) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 104 (by decide) (by decide)
    change x 104 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · omega
  · have d := dom 106 (by decide) (by decide)
    change x 106 ∈ [1,-1,2,-2,4,-4,8,-8] at d
    have hi : x 106 ≤ 4 := upper (106, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 109 (by decide) (by decide)
    change x 109 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have lo : (-2) ≤ x 109 := lower (109, (-2)) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 110 (by decide) (by decide)
    change x 110 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have hi : x 110 ≤ 4 := upper (110, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 111 (by decide) (by decide)
    change x 111 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32] at d
    have lo : (-8) ≤ x 111 := lower (111, (-8)) (by decide)
    have hi : x 111 ≤ 16 := upper (111, 16) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 112 (by decide) (by decide)
    change x 112 ∈ [1,-1,2,-2,4,-4] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 115 (by decide) (by decide)
    change x 115 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have lo : 4 ≤ x 115 := lower (115, 4) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · omega
  · have d := dom 117 (by decide) (by decide)
    change x 117 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have lo : 8 ≤ x 117 := lower (117, 8) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 118 (by decide) (by decide)
    change x 118 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have lo : 2 ≤ x 118 := lower (118, 2) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 119 (by decide) (by decide)
    change x 119 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32] at d
    have lo : 32 ≤ x 119 := lower (119, 32) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 121 (by decide) (by decide)
    change x 121 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    have lo : (-2) ≤ x 121 := lower (121, (-2)) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 123 (by decide) (by decide)
    change x 123 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32] at d
    have lo : (-4) ≤ x 123 := lower (123, (-4)) (by decide)
    have hi : x 123 ≤ 16 := upper (123, 16) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 125 (by decide) (by decide)
    change x 125 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32] at d
    have lo : (-4) ≤ x 125 := lower (125, (-4)) (by decide)
    have hi : x 125 ≤ 16 := upper (125, 16) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  · have d := dom 127 (by decide) (by decide)
    change x 127 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32,64,-64] at d
    have lo : (-8) ≤ x 127 := lower (127, (-8)) (by decide)
    have hi : x 127 ≤ 16 := upper (127, 16) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega

-- Missing position 55, step 1. Exact separation margin 194.
theorem gap55_0 (x : ℕ → ℤ) (h : Data x)
    (p55u : x 55 ≤ 2)
    (p111u : x 111 ≤ 8)
    : False := by
  have hw := h.test [(210,0),(-76,1),(-80,2),(40,3),(-80,4),(-18,5),(-11,7),(17,9),
    (-2,10),(-2,12),(5,13),(-3,14),(-85,16),(-53,17),(111,21),(42,22),
    (28,25),(1,27),(-57,29),(13,31),(-77,32),(-17,34),(41,36),(-12,38),
    (80,39),(17,40),(-37,41),(5,42),(-53,48),(80,49),(111,50),(-153,55),
    (29,56),(-58,58),(14,62),(30,63),(-100,64),(50,65),(65,70),(-60,73),
    (1,74),(1,76),(53,77),(-10,78),(54,80),(-13,82),(53,83),(-13,84),
    (-96,87),(15,88),(50,96),(-65,103),(-60,104),(66,105),(53,106),(-44,111),
    (-94,115),(53,116),(-94,117),(-96,118),(246,119),(-15,121)]
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  have b0 := h.b0
  have b1 := h.b1
  have b2 := h.b2
  have b3 := h.b3
  have b4 := h.b4
  have b5 := h.b5
  have b7 := h.b7
  have b9 := h.b9
  have b10 := h.b10
  have b12 := h.b12
  have b13 := h.b13
  have b14 := h.b14
  have b16 := h.b16
  have b17 := h.b17
  have b21 := h.b21
  have b22 := h.b22
  have b25 := h.b25
  have b27 := h.b27
  have b29 := h.b29
  have b31 := h.b31
  have b32 := h.b32
  have b34 := h.b34
  have b36 := h.b36
  have b38 := h.b38
  have b39 := h.b39
  have b40 := h.b40
  have b41 := h.b41
  have b42 := h.b42
  have b48 := h.b48
  have b49 := h.b49
  have b50 := h.b50
  have b56 := h.b56
  have b58 := h.b58
  have b62 := h.b62
  have b63 := h.b63
  have b64 := h.b64
  have b65 := h.b65
  have b70 := h.b70
  have b73 := h.b73
  have b74 := h.b74
  have b76 := h.b76
  have b77 := h.b77
  have b78 := h.b78
  have b80 := h.b80
  have b82 := h.b82
  have b83 := h.b83
  have b84 := h.b84
  have b87 := h.b87
  have b88 := h.b88
  have b96 := h.b96
  have b103 := h.b103
  have b104 := h.b104
  have b105 := h.b105
  have b106 := h.b106
  have b115 := h.b115
  have b116 := h.b116
  have b117 := h.b117
  have b118 := h.b118
  have b119 := h.b119
  have b121 := h.b121
  omega

-- Missing position 55, step 2. Exact separation margin 16.
theorem gap55_1 (x : ℕ → ℤ) (h : Data x)
    (p55u : x 55 ≤ 2)
    (p111l : 16 ≤ x 111)
    : False := by
  have hw := h.test [(10,0),(-9,1),(4,3),(-2,5),(-3,7),(14,8),(-8,10),(-8,12),
    (2,13),(-9,16),(-2,17),(10,21),(1,22),(-6,29),(6,31),(-9,32),
    (-2,34),(4,36),(-3,38),(10,39),(-2,41),(2,42),(-2,48),(9,49),
    (10,50),(-17,55),(-6,58),(6,62),(-15,64),(10,65),(5,70),(-6,73),
    (4,77),(2,78),(8,80),(-1,81),(4,83),(-11,87),(10,96),(1,97),
    (-11,103),(-6,104),(2,105),(4,106),(-1,112),(-16,115),(4,116),(-16,117),
    (-11,118),(40,119),(-2,121),(8,123),(8,125),(-14,127)]
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  have b0 := h.b0
  have b1 := h.b1
  have b3 := h.b3
  have b5 := h.b5
  have b7 := h.b7
  have b8 := h.b8
  have b10 := h.b10
  have b12 := h.b12
  have b13 := h.b13
  have b16 := h.b16
  have b17 := h.b17
  have b21 := h.b21
  have b22 := h.b22
  have b29 := h.b29
  have b31 := h.b31
  have b32 := h.b32
  have b34 := h.b34
  have b36 := h.b36
  have b38 := h.b38
  have b39 := h.b39
  have b41 := h.b41
  have b42 := h.b42
  have b48 := h.b48
  have b49 := h.b49
  have b50 := h.b50
  have b58 := h.b58
  have b62 := h.b62
  have b64 := h.b64
  have b65 := h.b65
  have b70 := h.b70
  have b73 := h.b73
  have b77 := h.b77
  have b78 := h.b78
  have b80 := h.b80
  have b81 := h.b81
  have b83 := h.b83
  have b87 := h.b87
  have b96 := h.b96
  have b97 := h.b97
  have b103 := h.b103
  have b104 := h.b104
  have b105 := h.b105
  have b106 := h.b106
  have b112 := h.b112
  have b115 := h.b115
  have b116 := h.b116
  have b117 := h.b117
  have b118 := h.b118
  have b119 := h.b119
  have b121 := h.b121
  have b127 := h.b127
  have c0 := h.le1
  have c1 := h.le2
  omega

-- Missing position 87, step 1. Exact separation margin 41.
theorem gap87_0 (x : ℕ → ℤ) (h : Data x)
    (p87u : x 87 ≤ 2)
    (p111u : x 111 ≤ 8)
    : False := by
  have hw := h.test [(189,0),(-43,1),(-43,2),(11,3),(-95,4),(-35,5),(5,8),(11,9),
    (-20,10),(20,13),(-72,16),(-43,17),(-7,19),(102,21),(36,22),(12,25),
    (-51,29),(23,31),(-128,32),(48,33),(-6,34),(99,36),(-32,37),(-32,38),
    (67,39),(-47,41),(23,42),(8,44),(26,49),(68,50),(-16,52),(-94,55),
    (10,56),(32,57),(-26,58),(-102,64),(-3,68),(51,69),(70,70),(23,72),
    (-31,73),(3,76),(7,77),(-27,78),(9,79),(51,80),(-31,82),(90,83),
    (-126,87),(1,92),(15,94),(74,96),(-23,100),(-67,103),(-50,104),(51,105),
    (35,106),(-20,111),(-82,115),(26,116),(-74,117),(-62,118),(208,119),(-16,121),
    (-12,123),(12,125)]
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  have b0 := h.b0
  have b1 := h.b1
  have b2 := h.b2
  have b3 := h.b3
  have b4 := h.b4
  have b5 := h.b5
  have b8 := h.b8
  have b9 := h.b9
  have b10 := h.b10
  have b13 := h.b13
  have b16 := h.b16
  have b17 := h.b17
  have b19 := h.b19
  have b21 := h.b21
  have b22 := h.b22
  have b25 := h.b25
  have b29 := h.b29
  have b31 := h.b31
  have b32 := h.b32
  have b33 := h.b33
  have b34 := h.b34
  have b36 := h.b36
  have b37 := h.b37
  have b38 := h.b38
  have b39 := h.b39
  have b41 := h.b41
  have b42 := h.b42
  have b44 := h.b44
  have b49 := h.b49
  have b50 := h.b50
  have b52 := h.b52
  have b55 := h.b55
  have b56 := h.b56
  have b57 := h.b57
  have b58 := h.b58
  have b64 := h.b64
  have b68 := h.b68
  have b69 := h.b69
  have b70 := h.b70
  have b72 := h.b72
  have b73 := h.b73
  have b76 := h.b76
  have b77 := h.b77
  have b78 := h.b78
  have b79 := h.b79
  have b80 := h.b80
  have b82 := h.b82
  have b83 := h.b83
  have b92 := h.b92
  have b94 := h.b94
  have b96 := h.b96
  have b100 := h.b100
  have b103 := h.b103
  have b104 := h.b104
  have b105 := h.b105
  have b106 := h.b106
  have b115 := h.b115
  have b116 := h.b116
  have b117 := h.b117
  have b118 := h.b118
  have b119 := h.b119
  have b121 := h.b121
  have c1 := h.le2
  omega

-- Missing position 87, step 2. Exact separation margin 16.
theorem gap87_1 (x : ℕ → ℤ) (h : Data x)
    (p87u : x 87 ≤ 2)
    (p111l : 16 ≤ x 111)
    : False := by
  have hw := h.test [(10,0),(-9,1),(4,3),(-9,4),(-2,5),(14,8),(-8,10),(-2,17),
    (-3,19),(10,21),(1,22),(-8,24),(2,25),(-6,29),(6,31),(-15,32),
    (10,33),(8,36),(-1,37),(4,39),(-6,41),(5,50),(-11,55),(4,57),
    (2,58),(-9,64),(-2,66),(-2,68),(9,69),(10,70),(-2,73),(2,74),
    (-6,78),(4,80),(-3,82),(10,83),(-17,87),(6,94),(10,96),(1,97),
    (-1,100),(-16,103),(-6,104),(2,105),(4,106),(-2,109),(8,111),(-11,115),
    (4,116),(-16,117),(-11,118),(40,119),(8,125),(-14,127)]
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  have b0 := h.b0
  have b1 := h.b1
  have b3 := h.b3
  have b4 := h.b4
  have b5 := h.b5
  have b8 := h.b8
  have b10 := h.b10
  have b17 := h.b17
  have b19 := h.b19
  have b21 := h.b21
  have b22 := h.b22
  have b24 := h.b24
  have b25 := h.b25
  have b29 := h.b29
  have b31 := h.b31
  have b32 := h.b32
  have b33 := h.b33
  have b36 := h.b36
  have b37 := h.b37
  have b39 := h.b39
  have b41 := h.b41
  have b50 := h.b50
  have b55 := h.b55
  have b57 := h.b57
  have b58 := h.b58
  have b64 := h.b64
  have b66 := h.b66
  have b68 := h.b68
  have b69 := h.b69
  have b70 := h.b70
  have b73 := h.b73
  have b74 := h.b74
  have b78 := h.b78
  have b80 := h.b80
  have b82 := h.b82
  have b83 := h.b83
  have b94 := h.b94
  have b96 := h.b96
  have b97 := h.b97
  have b100 := h.b100
  have b103 := h.b103
  have b104 := h.b104
  have b105 := h.b105
  have b106 := h.b106
  have b109 := h.b109
  have b115 := h.b115
  have b116 := h.b116
  have b117 := h.b117
  have b118 := h.b118
  have b119 := h.b119
  have b127 := h.b127
  have c0 := h.le1
  have c1 := h.le2
  omega

-- Missing position 103, step 1. Exact separation margin 6.
theorem gap103_0 (x : ℕ → ℤ) (h : Data x)
    (p103u : x 103 ≤ 2)
    (p127u : x 127 ≤ 8)
    : False := by
  have hw := h.test [(9,0),(-3,1),(-4,2),(3,3),(-4,4),(-4,5),(-3,7),(10,8),
    (-2,10),(-2,12),(-5,16),(7,21),(4,22),(-8,24),(2,30),(-3,32),
    (-4,34),(3,36),(-3,38),(13,39),(-6,41),(7,50),(-13,55),(6,57),
    (-8,64),(-2,66),(-2,68),(7,69),(11,70),(-5,73),(2,74),(2,76),
    (-10,78),(5,79),(9,80),(-2,81),(-4,82),(7,83),(-4,84),(-12,87),
    (3,88),(3,94),(5,97),(7,98),(-18,103),(-5,104),(6,105),(5,110),
    (-2,112),(-10,115),(7,116),(-10,117),(-12,118),(33,119),(-1,121),(-5,127)]
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  have b0 := h.b0
  have b1 := h.b1
  have b2 := h.b2
  have b3 := h.b3
  have b4 := h.b4
  have b5 := h.b5
  have b7 := h.b7
  have b8 := h.b8
  have b10 := h.b10
  have b12 := h.b12
  have b16 := h.b16
  have b21 := h.b21
  have b22 := h.b22
  have b24 := h.b24
  have b30 := h.b30
  have b32 := h.b32
  have b34 := h.b34
  have b36 := h.b36
  have b38 := h.b38
  have b39 := h.b39
  have b41 := h.b41
  have b50 := h.b50
  have b55 := h.b55
  have b57 := h.b57
  have b64 := h.b64
  have b66 := h.b66
  have b68 := h.b68
  have b69 := h.b69
  have b70 := h.b70
  have b73 := h.b73
  have b74 := h.b74
  have b76 := h.b76
  have b78 := h.b78
  have b79 := h.b79
  have b80 := h.b80
  have b81 := h.b81
  have b82 := h.b82
  have b83 := h.b83
  have b84 := h.b84
  have b87 := h.b87
  have b88 := h.b88
  have b94 := h.b94
  have b97 := h.b97
  have b98 := h.b98
  have b104 := h.b104
  have b105 := h.b105
  have b110 := h.b110
  have b112 := h.b112
  have b115 := h.b115
  have b116 := h.b116
  have b117 := h.b117
  have b118 := h.b118
  have b119 := h.b119
  have b121 := h.b121
  omega

-- Missing position 103, step 2. Exact separation margin 5.
theorem gap103_1 (x : ℕ → ℤ) (h : Data x)
    (p63u : x 63 ≤ (-8))
    (p103u : x 103 ≤ 2)
    (p127l : 16 ≤ x 127)
    : False := by
  have hw := h.test [(25,0),(-7,1),(-8,2),(4,3),(-8,4),(-5,5),(-1,7),(-2,10),
    (-2,12),(4,13),(-13,16),(2,18),(2,20),(9,21),(-1,24),(-4,29),
    (5,30),(-7,32),(-5,34),(4,36),(-1,38),(9,39),(-4,41),(4,42),
    (9,50),(-9,55),(7,57),(-4,58),(-3,63),(-15,64),(5,69),(10,70),
    (2,72),(-1,73),(2,74),(2,76),(-6,78),(1,79),(11,80),(-1,81),
    (-3,82),(5,83),(-3,84),(-9,87),(8,97),(5,98),(-13,103),(-1,104),
    (1,110),(-1,112),(-9,115),(5,116),(-9,117),(-9,118),(23,119),(-2,121),
    (2,127)]
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  have b0 := h.b0
  have b1 := h.b1
  have b2 := h.b2
  have b3 := h.b3
  have b4 := h.b4
  have b5 := h.b5
  have b7 := h.b7
  have b10 := h.b10
  have b12 := h.b12
  have b13 := h.b13
  have b16 := h.b16
  have b18 := h.b18
  have b20 := h.b20
  have b21 := h.b21
  have b24 := h.b24
  have b29 := h.b29
  have b30 := h.b30
  have b32 := h.b32
  have b34 := h.b34
  have b36 := h.b36
  have b38 := h.b38
  have b39 := h.b39
  have b41 := h.b41
  have b42 := h.b42
  have b50 := h.b50
  have b55 := h.b55
  have b57 := h.b57
  have b58 := h.b58
  have b64 := h.b64
  have b69 := h.b69
  have b70 := h.b70
  have b72 := h.b72
  have b73 := h.b73
  have b74 := h.b74
  have b76 := h.b76
  have b78 := h.b78
  have b79 := h.b79
  have b80 := h.b80
  have b81 := h.b81
  have b82 := h.b82
  have b83 := h.b83
  have b84 := h.b84
  have b87 := h.b87
  have b97 := h.b97
  have b98 := h.b98
  have b104 := h.b104
  have b110 := h.b110
  have b112 := h.b112
  have b115 := h.b115
  have b116 := h.b116
  have b117 := h.b117
  have b118 := h.b118
  have b119 := h.b119
  have b121 := h.b121
  omega

-- Missing position 103, step 3. Exact separation margin 6.
theorem gap103_2 (x : ℕ → ℤ) (h : Data x)
    (p103u : x 103 ≤ 2)
    (p123u : x 123 ≤ 8)
    (p127l : 16 ≤ x 127)
    : False := by
  have hw := h.test [(186,0),(-34,1),(-46,2),(15,3),(-84,4),(-42,5),(-42,7),(13,11),
    (34,13),(-119,16),(-13,17),(28,18),(66,20),(85,21),(-63,24),(33,25),
    (-49,29),(32,30),(-35,32),(-69,34),(5,36),(-4,38),(150,39),(47,40),
    (-77,41),(-17,47),(87,50),(-15,52),(-119,55),(12,56),(63,57),(-28,58),
    (-152,64),(51,65),(-3,66),(36,69),(115,70),(-46,73),(16,74),(51,76),
    (-83,78),(15,79),(172,80),(-55,81),(-66,82),(36,83),(-97,84),(-37,87),
    (40,88),(7,90),(69,96),(18,98),(-134,103),(-87,104),(78,105),(56,106),
    (-70,112),(74,116),(-28,117),(-60,118),(131,119),(-64,123),(-36,125),(53,127)]
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  have b0 := h.b0
  have b1 := h.b1
  have b2 := h.b2
  have b3 := h.b3
  have b4 := h.b4
  have b5 := h.b5
  have b7 := h.b7
  have b11 := h.b11
  have b13 := h.b13
  have b16 := h.b16
  have b17 := h.b17
  have b18 := h.b18
  have b20 := h.b20
  have b21 := h.b21
  have b24 := h.b24
  have b25 := h.b25
  have b29 := h.b29
  have b30 := h.b30
  have b32 := h.b32
  have b34 := h.b34
  have b36 := h.b36
  have b38 := h.b38
  have b39 := h.b39
  have b40 := h.b40
  have b41 := h.b41
  have b47 := h.b47
  have b50 := h.b50
  have b52 := h.b52
  have b55 := h.b55
  have b56 := h.b56
  have b57 := h.b57
  have b58 := h.b58
  have b64 := h.b64
  have b65 := h.b65
  have b66 := h.b66
  have b69 := h.b69
  have b70 := h.b70
  have b73 := h.b73
  have b74 := h.b74
  have b76 := h.b76
  have b78 := h.b78
  have b79 := h.b79
  have b80 := h.b80
  have b81 := h.b81
  have b82 := h.b82
  have b83 := h.b83
  have b84 := h.b84
  have b87 := h.b87
  have b88 := h.b88
  have b90 := h.b90
  have b96 := h.b96
  have b98 := h.b98
  have b104 := h.b104
  have b105 := h.b105
  have b106 := h.b106
  have b112 := h.b112
  have b116 := h.b116
  have b117 := h.b117
  have b118 := h.b118
  have b119 := h.b119
  have b125 := h.b125
  omega

-- Missing position 103, step 4. Exact separation margin 44.
theorem gap103_3 (x : ℕ → ℤ) (h : Data x)
    (p47l : 16 ≤ x 47)
    (p103u : x 103 ≤ 2)
    (p123l : 16 ≤ x 123)
    : False := by
  have hw := h.test [(26,0),(-29,1),(17,3),(-6,5),(-3,6),(-5,7),(62,8),(8,9),
    (-35,10),(-35,12),(-33,16),(9,18),(-4,19),(9,20),(19,21),(-21,24),
    (21,30),(-29,32),(-6,34),(17,36),(-5,38),(23,39),(8,40),(-22,41),
    (14,47),(30,49),(19,50),(-4,52),(-45,55),(-35,64),(23,69),(12,70),
    (-15,73),(1,74),(1,76),(6,78),(7,79),(37,80),(-11,82),(23,83),
    (-11,84),(-38,87),(33,97),(23,98),(-56,103),(-15,104),(8,105),(7,110),
    (-70,115),(23,116),(-70,117),(-38,118),(155,119),(-13,121),(34,123),(34,125),
    (-55,127)]
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  have b0 := h.b0
  have b1 := h.b1
  have b3 := h.b3
  have b5 := h.b5
  have b6 := h.b6
  have b7 := h.b7
  have b8 := h.b8
  have b9 := h.b9
  have b10 := h.b10
  have b12 := h.b12
  have b16 := h.b16
  have b18 := h.b18
  have b19 := h.b19
  have b20 := h.b20
  have b21 := h.b21
  have b24 := h.b24
  have b30 := h.b30
  have b32 := h.b32
  have b34 := h.b34
  have b36 := h.b36
  have b38 := h.b38
  have b39 := h.b39
  have b40 := h.b40
  have b41 := h.b41
  have b49 := h.b49
  have b50 := h.b50
  have b52 := h.b52
  have b55 := h.b55
  have b64 := h.b64
  have b69 := h.b69
  have b70 := h.b70
  have b73 := h.b73
  have b74 := h.b74
  have b76 := h.b76
  have b78 := h.b78
  have b79 := h.b79
  have b80 := h.b80
  have b82 := h.b82
  have b83 := h.b83
  have b84 := h.b84
  have b87 := h.b87
  have b97 := h.b97
  have b98 := h.b98
  have b104 := h.b104
  have b105 := h.b105
  have b110 := h.b110
  have b115 := h.b115
  have b116 := h.b116
  have b117 := h.b117
  have b118 := h.b118
  have b119 := h.b119
  have b121 := h.b121
  have b127 := h.b127
  have c1 := h.le2
  omega

-- Missing position 103, step 5. Exact separation margin 71.
theorem gap103_4 (x : ℕ → ℤ) (h : Data x)
    (p47u : x 47 ≤ 8)
    (p63l : (-4) ≤ x 63)
    (p103u : x 103 ≤ 2)
    (p123l : 16 ≤ x 123)
    : False := by
  have hw := h.test [(38,0),(-6,1),(5,3),(-52,5),(-12,7),(5,8),(-14,10),(-14,12),
    (50,13),(-40,16),(4,18),(4,20),(57,21),(2,22),(8,25),(-50,29),
    (15,30),(-6,32),(-52,34),(5,36),(-12,38),(92,39),(-20,41),(50,42),
    (-57,47),(57,50),(-84,55),(8,56),(13,57),(-50,58),(56,63),(-18,64),
    (16,65),(7,69),(22,70),(-30,73),(4,74),(4,76),(-27,78),(22,79),
    (-6,82),(7,83),(-6,84),(-22,87),(27,88),(16,96),(7,98),(-50,103),
    (-30,104),(35,105),(22,110),(-22,115),(7,116),(-22,117),(-22,118),(86,119),
    (-16,121),(10,123),(10,125),(-31,127)]
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  have b0 := h.b0
  have b1 := h.b1
  have b3 := h.b3
  have b5 := h.b5
  have b7 := h.b7
  have b8 := h.b8
  have b10 := h.b10
  have b12 := h.b12
  have b13 := h.b13
  have b16 := h.b16
  have b18 := h.b18
  have b20 := h.b20
  have b21 := h.b21
  have b22 := h.b22
  have b25 := h.b25
  have b29 := h.b29
  have b30 := h.b30
  have b32 := h.b32
  have b34 := h.b34
  have b36 := h.b36
  have b38 := h.b38
  have b39 := h.b39
  have b41 := h.b41
  have b42 := h.b42
  have b50 := h.b50
  have b55 := h.b55
  have b56 := h.b56
  have b57 := h.b57
  have b58 := h.b58
  have b64 := h.b64
  have b65 := h.b65
  have b69 := h.b69
  have b70 := h.b70
  have b73 := h.b73
  have b74 := h.b74
  have b76 := h.b76
  have b78 := h.b78
  have b79 := h.b79
  have b82 := h.b82
  have b83 := h.b83
  have b84 := h.b84
  have b87 := h.b87
  have b88 := h.b88
  have b96 := h.b96
  have b98 := h.b98
  have b104 := h.b104
  have b105 := h.b105
  have b110 := h.b110
  have b115 := h.b115
  have b116 := h.b116
  have b117 := h.b117
  have b118 := h.b118
  have b119 := h.b119
  have b121 := h.b121
  have b127 := h.b127
  have c1 := h.le2
  omega

end CubeGap

/-- The excluded small values leave four disjoint cases, including all six maxima just once. -/
theorem OG.Split.S339bede8548d9fa42b4c968883769906 :
    (∀ x : ℕ → ℤ, x 0 = 1 → (∀ i : Fin 128, i.val ≠ 0 → i.val ∉ [116,105,83,39,78,29,58] → x i.val ∈ (List.range (Finset.univ.filter (fun j : Fin 7 => i.val.testBit j.val)).card).flatMap (fun k => [(2:ℤ)^k,-2^k])) → (∀ w : List (ℤ × ℕ), (∀ j ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56,64,65,66,67,68,69,70,72,73,74,76,80,81,82,84,88,96,97,98,100,104,112], (w.map (fun p => if j &&& p.2 = j then p.1 else 0)).sum = 0) → (w.map (fun p => p.1 * x p.2)).sum = 0) → [x 116,x 105,x 83,x 39,x 78,x 29,x 58] ∈ [[16,16,16,16,-16,-16,-16]] → x 111 ≤ x 123 → x 123 ≤ x 125 → (∀ p : ℕ × ℤ, p ∈ [(23,-4),(47,-4),(54,-4),(55,2),(63,-16),(86,-4),(87,2),(91,-4),(95,-16),(103,2),(107,-2),(109,-2),(111,-8),(115,4),(117,8),(118,2),(119,32),(121,-2),(123,-4),(124,-4),(125,-4),(126,-16),(127,-8)] → p.2 ≤ x p.1) → (∀ p : ℕ × ℤ, p ∈ [(31,4),(57,4),(59,4),(61,4),(62,4),(63,4),(77,4),(79,4),(93,4),(94,4),(95,4),(106,4),(110,4),(111,16),(122,4),(123,16),(125,16),(126,4),(127,16)] → x p.1 ≤ p.2) → 82 ≤ x 55+x 87+x 103+x 115+x 117+x 118 → x 59+x 61+x 79+x 93+x 110+x 122 ≤ (-36) → 12 ≤ x 107+x 109+x 121 → x 31+x 62+x 94 ≤ (-1) → (-5) ≤ x 47+x 91+x 124 → x 63+x 95+x 126 ≤ 8 → (x 87 = 16 ∧ x 103 = 16 ∧ x 115 = 16 ∧ x 117 = 16 ∧ x 118 = 16 ∧ (x 55 = 4 ∨ x 55 = 8)) → False) →
    (∀ x : ℕ → ℤ, x 0 = 1 → (∀ i : Fin 128, i.val ≠ 0 → i.val ∉ [116,105,83,39,78,29,58] → x i.val ∈ (List.range (Finset.univ.filter (fun j : Fin 7 => i.val.testBit j.val)).card).flatMap (fun k => [(2:ℤ)^k,-2^k])) → (∀ w : List (ℤ × ℕ), (∀ j ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56,64,65,66,67,68,69,70,72,73,74,76,80,81,82,84,88,96,97,98,100,104,112], (w.map (fun p => if j &&& p.2 = j then p.1 else 0)).sum = 0) → (w.map (fun p => p.1 * x p.2)).sum = 0) → [x 116,x 105,x 83,x 39,x 78,x 29,x 58] ∈ [[16,16,16,16,-16,-16,-16]] → x 111 ≤ x 123 → x 123 ≤ x 125 → (∀ p : ℕ × ℤ, p ∈ [(23,-4),(47,-4),(54,-4),(55,2),(63,-16),(86,-4),(87,2),(91,-4),(95,-16),(103,2),(107,-2),(109,-2),(111,-8),(115,4),(117,8),(118,2),(119,32),(121,-2),(123,-4),(124,-4),(125,-4),(126,-16),(127,-8)] → p.2 ≤ x p.1) → (∀ p : ℕ × ℤ, p ∈ [(31,4),(57,4),(59,4),(61,4),(62,4),(63,4),(77,4),(79,4),(93,4),(94,4),(95,4),(106,4),(110,4),(111,16),(122,4),(123,16),(125,16),(126,4),(127,16)] → x p.1 ≤ p.2) → 82 ≤ x 55+x 87+x 103+x 115+x 117+x 118 → x 59+x 61+x 79+x 93+x 110+x 122 ≤ (-36) → 12 ≤ x 107+x 109+x 121 → x 31+x 62+x 94 ≤ (-1) → (-5) ≤ x 47+x 91+x 124 → x 63+x 95+x 126 ≤ 8 → (x 55 = 16 ∧ x 103 = 16 ∧ x 115 = 16 ∧ x 117 = 16 ∧ x 118 = 16 ∧ (x 87 = 4 ∨ x 87 = 8)) → False) →
    (∀ x : ℕ → ℤ, x 0 = 1 → (∀ i : Fin 128, i.val ≠ 0 → i.val ∉ [116,105,83,39,78,29,58] → x i.val ∈ (List.range (Finset.univ.filter (fun j : Fin 7 => i.val.testBit j.val)).card).flatMap (fun k => [(2:ℤ)^k,-2^k])) → (∀ w : List (ℤ × ℕ), (∀ j ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56,64,65,66,67,68,69,70,72,73,74,76,80,81,82,84,88,96,97,98,100,104,112], (w.map (fun p => if j &&& p.2 = j then p.1 else 0)).sum = 0) → (w.map (fun p => p.1 * x p.2)).sum = 0) → [x 116,x 105,x 83,x 39,x 78,x 29,x 58] ∈ [[16,16,16,16,-16,-16,-16]] → x 111 ≤ x 123 → x 123 ≤ x 125 → (∀ p : ℕ × ℤ, p ∈ [(23,-4),(47,-4),(54,-4),(55,2),(63,-16),(86,-4),(87,2),(91,-4),(95,-16),(103,2),(107,-2),(109,-2),(111,-8),(115,4),(117,8),(118,2),(119,32),(121,-2),(123,-4),(124,-4),(125,-4),(126,-16),(127,-8)] → p.2 ≤ x p.1) → (∀ p : ℕ × ℤ, p ∈ [(31,4),(57,4),(59,4),(61,4),(62,4),(63,4),(77,4),(79,4),(93,4),(94,4),(95,4),(106,4),(110,4),(111,16),(122,4),(123,16),(125,16),(126,4),(127,16)] → x p.1 ≤ p.2) → 82 ≤ x 55+x 87+x 103+x 115+x 117+x 118 → x 59+x 61+x 79+x 93+x 110+x 122 ≤ (-36) → 12 ≤ x 107+x 109+x 121 → x 31+x 62+x 94 ≤ (-1) → (-5) ≤ x 47+x 91+x 124 → x 63+x 95+x 126 ≤ 8 → (x 55 = 16 ∧ x 87 = 16 ∧ x 115 = 16 ∧ x 117 = 16 ∧ x 118 = 16 ∧ (x 103 = 4 ∨ x 103 = 8)) → False) →
    (∀ x : ℕ → ℤ, x 0 = 1 → (∀ i : Fin 128, i.val ≠ 0 → i.val ∉ [116,105,83,39,78,29,58] → x i.val ∈ (List.range (Finset.univ.filter (fun j : Fin 7 => i.val.testBit j.val)).card).flatMap (fun k => [(2:ℤ)^k,-2^k])) → (∀ w : List (ℤ × ℕ), (∀ j ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56,64,65,66,67,68,69,70,72,73,74,76,80,81,82,84,88,96,97,98,100,104,112], (w.map (fun p => if j &&& p.2 = j then p.1 else 0)).sum = 0) → (w.map (fun p => p.1 * x p.2)).sum = 0) → [x 116,x 105,x 83,x 39,x 78,x 29,x 58] ∈ [[16,16,16,16,-16,-16,-16]] → x 111 ≤ x 123 → x 123 ≤ x 125 → (∀ p : ℕ × ℤ, p ∈ [(23,-4),(47,-4),(54,-4),(55,2),(63,-16),(86,-4),(87,2),(91,-4),(95,-16),(103,2),(107,-2),(109,-2),(111,-8),(115,4),(117,8),(118,2),(119,32),(121,-2),(123,-4),(124,-4),(125,-4),(126,-16),(127,-8)] → p.2 ≤ x p.1) → (∀ p : ℕ × ℤ, p ∈ [(31,4),(57,4),(59,4),(61,4),(62,4),(63,4),(77,4),(79,4),(93,4),(94,4),(95,4),(106,4),(110,4),(111,16),(122,4),(123,16),(125,16),(126,4),(127,16)] → x p.1 ≤ p.2) → 82 ≤ x 55+x 87+x 103+x 115+x 117+x 118 → x 59+x 61+x 79+x 93+x 110+x 122 ≤ (-36) → 12 ≤ x 107+x 109+x 121 → x 31+x 62+x 94 ≤ (-1) → (-5) ≤ x 47+x 91+x 124 → x 63+x 95+x 126 ≤ 8 → (x 55 = 16 ∧ x 87 = 16 ∧ x 103 = 16 ∧ x 115 = 16 ∧ x 117 = 16 ∧ x 118 = 16) → False) →
    (∀ x : ℕ → ℤ, x 0 = 1 → (∀ i : Fin 128, i.val ≠ 0 → i.val ∉ [116,105,83,39,78,29,58] → x i.val ∈ (List.range (Finset.univ.filter (fun j : Fin 7 => i.val.testBit j.val)).card).flatMap (fun k => [(2:ℤ)^k,-2^k])) → (∀ w : List (ℤ × ℕ), (∀ j ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56,64,65,66,67,68,69,70,72,73,74,76,80,81,82,84,88,96,97,98,100,104,112], (w.map (fun p => if j &&& p.2 = j then p.1 else 0)).sum = 0) → (w.map (fun p => p.1 * x p.2)).sum = 0) → [x 116,x 105,x 83,x 39,x 78,x 29,x 58] ∈ [[16,16,16,16,-16,-16,-16]] → x 111 ≤ x 123 → x 123 ≤ x 125 → (∀ p : ℕ × ℤ, p ∈ [(23,-4),(47,-4),(54,-4),(55,2),(63,-16),(86,-4),(87,2),(91,-4),(95,-16),(103,2),(107,-2),(109,-2),(111,-8),(115,4),(117,8),(118,2),(119,32),(121,-2),(123,-4),(124,-4),(125,-4),(126,-16),(127,-8)] → p.2 ≤ x p.1) → (∀ p : ℕ × ℤ, p ∈ [(31,4),(57,4),(59,4),(61,4),(62,4),(63,4),(77,4),(79,4),(93,4),(94,4),(95,4),(106,4),(110,4),(111,16),(122,4),(123,16),(125,16),(126,4),(127,16)] → x p.1 ≤ p.2) → 82 ≤ x 55+x 87+x 103+x 115+x 117+x 118 → x 59+x 61+x 79+x 93+x 110+x 122 ≤ (-36) → 12 ≤ x 107+x 109+x 121 → x 31+x 62+x 94 ≤ (-1) → (-5) ≤ x 47+x 91+x 124 → x 63+x 95+x 126 ≤ 8 → ((x 87=16 ∧ x 103=16 ∧ x 115=16 ∧ x 117=16 ∧ x 118=16) ∨ (x 55=16 ∧ x 103=16 ∧ x 115=16 ∧ x 117=16 ∧ x 118=16) ∨ (x 55=16 ∧ x 87=16 ∧ x 115=16 ∧ x 117=16 ∧ x 118=16)) → False) := by
  intro q55 q87 q103 full x h0 dom test code le1 le2 lower upper a b c d e f pattern
  have g := CubeGap.collect x h0 dom test code le1 le2 lower upper
  have b55 := g.b55
  have b87 := g.b87
  have b103 := g.b103
  have d111 : x 111 ≤ 8 ∨ 16 ≤ x 111 := by
    have d := dom 111 (by decide) (by decide)
    change x 111 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  have d127 : x 127 ≤ 8 ∨ 16 ≤ x 127 := by
    have d := dom 127 (by decide) (by decide)
    change x 127 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32,64,-64] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  have d63 : x 63 ≤ -8 ∨ -4 ≤ x 63 := by
    have d := dom 63 (by decide) (by decide)
    change x 63 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  have d123 : x 123 ≤ 8 ∨ 16 ≤ x 123 := by
    have d := dom 123 (by decide) (by decide)
    change x 123 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16,32,-32] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  have d47 : x 47 ≤ 8 ∨ 16 ≤ x 47 := by
    have d := dom 47 (by decide) (by decide)
    change x 47 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  have cut55 : 2 < x 55 := by
    apply Int.lt_of_not_ge
    intro h
    rcases d111 with u | u
    · exact CubeGap.gap55_0 x g h u
    · exact CubeGap.gap55_1 x g h u
  have cut87 : 2 < x 87 := by
    apply Int.lt_of_not_ge
    intro h
    rcases d111 with u | u
    · exact CubeGap.gap87_0 x g h u
    · exact CubeGap.gap87_1 x g h u
  have cut103 : 2 < x 103 := by
    apply Int.lt_of_not_ge
    intro h
    rcases d127 with t | t
    · exact CubeGap.gap103_0 x g h t
    rcases d63 with r | r
    · exact CubeGap.gap103_1 x g r h t
    rcases d123 with p | p
    · exact CubeGap.gap103_2 x g h p t
    rcases d47 with v | v
    · exact CubeGap.gap103_4 x g v r h p
    · exact CubeGap.gap103_3 x g v h p
  have v55 : x 55 = 16 ∨ x 55 = 4 ∨ x 55 = 8 := by
    have d := dom 55 (by decide) (by decide)
    change x 55 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  have v87 : x 87 = 16 ∨ x 87 = 4 ∨ x 87 = 8 := by
    have d := dom 87 (by decide) (by decide)
    change x 87 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  have v103 : x 103 = 16 ∨ x 103 = 4 ∨ x 103 = 8 := by
    have d := dom 103 (by decide) (by decide)
    change x 103 ∈ [1,-1,2,-2,4,-4,8,-8,16,-16] at d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at d
    omega
  rcases pattern with u | u | u
  · rcases v55 with w | w
    · apply full x h0 dom test code le1 le2 lower upper a b c d e f
      exact ⟨w, (by omega), (by omega), (by omega), (by omega), (by omega)⟩
    · apply q55 x h0 dom test code le1 le2 lower upper a b c d e f
      exact ⟨(by omega), (by omega), (by omega), (by omega), (by omega), w⟩
  · rcases v87 with w | w
    · apply full x h0 dom test code le1 le2 lower upper a b c d e f
      exact ⟨(by omega), w, (by omega), (by omega), (by omega), (by omega)⟩
    · apply q87 x h0 dom test code le1 le2 lower upper a b c d e f
      exact ⟨(by omega), (by omega), (by omega), (by omega), (by omega), w⟩
  · rcases v103 with w | w
    · apply full x h0 dom test code le1 le2 lower upper a b c d e f
      exact ⟨(by omega), (by omega), w, (by omega), (by omega), (by omega)⟩
    · apply q103 x h0 dom test code le1 le2 lower upper a b c d e f
      exact ⟨(by omega), (by omega), (by omega), (by omega), (by omega), w⟩
