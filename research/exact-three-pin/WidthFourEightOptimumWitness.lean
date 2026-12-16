import Std
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def widthFourEightCubes : List (Nat × Nat) :=
  [(39,32), (45,8), (51,49), (54,50), (54,54), (156,16), (172,128), (60,20), (71,4), (71,68), (75,74), (77,73), (77,77), (83,1), (83,2), (83,3), (120,24), (120,64), (120,96)]

def widthFourEightDegree (i : Nat) : Nat :=
  (widthFourEightCubes.filter fun c => c.1.testBit i).length

theorem widthFourEightWitness :
    widthFourEightCubes.length = 19 ∧
    (widthFourEightCubes.all fun p => ((List.range 8).filter fun i => p.1.testBit i).length == 4 &&
      (p.2 &&& p.1 == p.2)) = true ∧
    (List.range 256).all (fun x => (widthFourEightCubes.any fun c => x &&& c.1 == c.2) == (x != 0)) = true ∧
    ((List.range 8).map widthFourEightDegree == [11,10,11,10,11,10,11,2]) = true := by
  decide

#print axioms widthFourEightWitness
