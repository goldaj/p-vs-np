import Std

namespace RingTransfer

abbrev Mat := Fin 16

def bit (a : Nat) (i j : Nat) : Bool := Nat.testBit a (2*i+j)
def xor (a b : Bool) : Bool := !(a == b)
def cell (a b : Nat) (i j : Nat) : Bool :=
  xor (bit a i 0 && bit b 0 j) (bit a i 1 && bit b 1 j)
def mul (a b : Nat) : Nat :=
  (if cell a b 0 0 then 1 else 0) +
  (if cell a b 0 1 then 2 else 0) +
  (if cell a b 1 0 then 4 else 0) +
  (if cell a b 1 1 then 8 else 0)
def valid (a : Nat) : Bool := bit a 0 0 && bit a 1 1
def rowParity (a i : Nat) : Bool := xor (bit a i 0) (bit a i 1)
def oddEntries (a : Nat) : Bool := xor (rowParity a 0) (rowParity a 1)
def fixes (a : Nat) : Bool := rowParity a 0 && rowParity a 1
def allowed (a : Nat) : Bool := a == 7 || a == 11 || a == 13 || a == 14

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem local_classify :
  ∀ a b : Mat, valid (mul a.val b.val) = true →
    valid (mul b.val a.val) = true → oddEntries b.val = true →
    (mul a.val b.val = 9 ∧ mul b.val a.val = 9 ∧ allowed a.val = true) ∨
    (mul a.val b.val ≠ 9 ∧ mul b.val a.val ≠ 9 ∧ fixes a.val = true) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem identity_enables :
  ∀ a b : Mat, mul a.val b.val = 9 → mul b.val a.val = 9 →
    allowed a.val = true → oddEntries b.val = true := by
  decide

#print axioms local_classify
#print axioms identity_enables

end RingTransfer
