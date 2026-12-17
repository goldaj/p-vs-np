import Std

/-! Integer-scaled exact arithmetic for a specific five-by-five certificate.
The proof that the computed certificate implies all-dimensions rigidity is separate. -/
namespace CorankThreeArithmetic

def diagonalNumerators : List Int := [161, 977, 127, 733, 1135]
def diagonalDenominators : List Int := [5797, 15470, 1155, 3584, 2821]
def deltaNumerators : List Int := [-162, 81, -4, 81, -1620]
def deltaDenominators : List Int := [202895, 123760, 3465, 17920, 31031]
def rowScale : List Int := [556512, 46410, 9240, 10752, 135408]
def grid : List (List Int) := [[15456, 16368, 16864, 17391, 17952], [2730, 2931, 3094, 3315, 3570], [840, 924, 1016, 1155, 1320], [1344, 1536, 1792, 2199, 2688], [21840, 26040, 32240, 42315, 54480]]

def fixed (i j : Nat) : Int := grid[i]![j]!

def numerator (i j : Nat) : Int :=
  if i = j then diagonalNumerators[i]! else (i : Int) + 1

def denominator (i j : Nat) : Int :=
  if i = j then diagonalDenominators[i]! else 36 - ((i : Int) + 1) * ((j : Int) + 1)

def tr : List (Nat × Nat × Nat) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),
   (1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def det3 (r s : Nat × Nat × Nat) : Int :=
  let (i,j,k) := r
  let (a,b,c) := s
  fixed i a * (fixed j b * fixed k c - fixed j c * fixed k b)
  - fixed i b * (fixed j a * fixed k c - fixed j c * fixed k a)
  + fixed i c * (fixed j a * fixed k b - fixed j b * fixed k a)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem all_order_three_calculations :
    tr.all (fun r => tr.all (fun s => decide (det3 r s = 0))) = true := by decide

theorem one_order_two_calculation :
    fixed 0 2 * fixed 1 3 - fixed 0 3 * fixed 1 2 ≠ 0 := by decide

theorem row_scaling_verified :
    (List.range 5).all (fun i => (List.range 5).all (fun j =>
      decide (fixed i j * denominator i j = rowScale[i]! * numerator i j ∧
        denominator i j ≠ 0 ∧ rowScale[i]! ≠ 0))) = true := by decide

def unmodifiedDiagonalDen (i : Nat) : Int := 36 - (((i : Int)+1)*((i : Int)+1))

theorem five_nonzero_diagonal_edits :
    (List.range 5).all (fun i =>
      decide ((diagonalNumerators[i]! * unmodifiedDiagonalDen i -
          ((i : Int)+1) * diagonalDenominators[i]!) * deltaDenominators[i]! =
          deltaNumerators[i]! * (diagonalDenominators[i]! * unmodifiedDiagonalDen i)
        ∧ unmodifiedDiagonalDen i ≠ 0 ∧ deltaNumerators[i]! ≠ 0
        ∧ deltaDenominators[i]! ≠ 0)) = true := by decide

#print axioms all_order_three_calculations
#print axioms one_order_two_calculation
#print axioms row_scaling_verified
#print axioms five_nonzero_diagonal_edits

end CorankThreeArithmetic
