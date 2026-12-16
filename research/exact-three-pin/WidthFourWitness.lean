import Std
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def width (n mask : Nat) : Nat :=
  ((List.range n).filter fun i => mask.testBit i).length

def cube (p : Nat × Nat) (x : Nat) : Bool :=
  x &&& p.1 == p.2

def w4n6 : List (Nat × Nat) :=
  ((List.range 15).map fun i => (30, 2 * (i + 1))) ++ [(29, 1), (39, 32)]

theorem widthFourWitness :
    w4n6.length = 17 ∧
    (w4n6.all fun p => width 6 p.1 == 4 && (p.2 &&& p.1 == p.2)) = true ∧
    (List.range 64).all (fun x => (w4n6.any fun p => cube p x) == (x != 0)) = true := by
  decide

#print axioms widthFourWitness
