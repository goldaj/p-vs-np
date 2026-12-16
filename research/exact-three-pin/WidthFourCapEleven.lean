import Std
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def cap11Cubes : List (Nat × Nat) :=
  [(30,16), (39,32), (45,8), (54,50), (54,54), (58,34), (58,42), (71,4), (77,73), (86,84), (92,64), (92,68), (92,76), (99,2), (99,33), (105,1), (105,9), (114,82)]

def cap11Degree (i : Nat) : Nat :=
  (cap11Cubes.filter fun c => c.1.testBit i).length

theorem cap11Witness :
    cap11Cubes.length = 18 ∧
    (cap11Cubes.all fun p => ((List.range 7).filter fun i => p.1.testBit i).length == 4 &&
      (p.2 &&& p.1 == p.2)) = true ∧
    (List.range 128).all (fun x => (cap11Cubes.any fun c => x &&& c.1 == c.2) == (x != 0)) = true ∧
    ((List.range 7).map cap11Degree == [8,11,11,10,10,11,11]) = true := by
  decide

#print axioms cap11Witness
