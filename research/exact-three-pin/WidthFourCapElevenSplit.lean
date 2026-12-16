import Std
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def cap11SplitCubes : List (Nat × Nat) :=
  [(39,32), (45,8), (51,49), (54,50), (54,54), (60,16), (60,20), (71,4), (71,68), (75,74), (77,73), (77,77), (83,1), (83,2), (83,3), (120,24), (120,64), (120,96)]

def cap11SplitDegree (i : Nat) : Nat :=
  (cap11SplitCubes.filter fun c => c.1.testBit i).length

theorem cap11SplitWitness :
    cap11SplitCubes.length = 18 ∧
    (cap11SplitCubes.all fun p => ((List.range 7).filter fun i => p.1.testBit i).length == 4 &&
      (p.2 &&& p.1 == p.2)) = true ∧
    (List.range 128).all (fun x => (cap11SplitCubes.any fun c => x &&& c.1 == c.2) == (x != 0)) = true ∧
    ((List.range 7).map cap11SplitDegree == [11,10,10,9,11,10,11]) = true ∧
    (cap11SplitCubes.any fun c => c == (60,16)) = true := by
  decide

#print axioms cap11SplitWitness
