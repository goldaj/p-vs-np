import Std
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def cap12Cubes : List (Nat × Nat) := [(43,2), (45,1), (54,4), (51,32), (30,20), (54,48), (45,9), (43,34), (27,10), (53,33), (39,7), (30,28), (27,26), (53,37), (51,51), (15,8), (60,16)]

def cap12Degree (i : Nat) : Nat :=
  (cap12Cubes.filter fun c => c.1.testBit i).length

theorem cap12Witness :
    cap12Cubes.length = 17 ∧
    (cap12Cubes.all fun p => ((List.range 6).filter fun i => p.1.testBit i).length == 4 &&
      (p.2 &&& p.1 == p.2)) = true ∧
    (List.range 64).all (fun x => (cap12Cubes.any fun c => x &&& c.1 == c.2) == (x != 0)) = true ∧
    ((List.range 6).map cap12Degree == [12,12,11,10,11,12]) = true ∧
    (cap12Cubes.any fun c => c == (60,16)) = true := by
  decide

#print axioms cap12Witness
