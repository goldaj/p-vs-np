import Lean
namespace RectangleExclusion3
def I := List.range 3
def nonemptyMasks := (List.range 8).drop 1
def conflict (m row col : Nat) : Bool := m.testBit (3 * row + col)

def exact (m r c : Nat) : Bool :=
  nonemptyMasks.any fun a => nonemptyMasks.any fun b =>
    !a.testBit r && !b.testBit c &&
    (I.all fun i => a.testBit i ==
      !(I.any fun j => b.testBit j && conflict m i j)) &&
    (I.all fun j => b.testBit j ==
      !(I.any fun i => a.testBit i && conflict m i j))

def localWitness (m r c : Nat) : Bool :=
  I.any fun i => I.any fun j =>
    i != r && j != c && conflict m i c && conflict m r j && !conflict m i j

def check : Bool :=
  (List.range 512).all fun m =>
    I.all fun r => I.all fun c => exact m r c == localWitness m r c

set_option maxRecDepth 4096 in
theorem allMatAndExclusions : check = true := by native_decide
end RectangleExclusion3
