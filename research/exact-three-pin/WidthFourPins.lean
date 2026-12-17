import Lean
namespace WidthFourPins

def cubes9 : List (Nat × Nat) := [(15,0), (22,1), (41,2), (74,4), (133,8), (48,3), (384,17), (272,34), (192,12), (288,68), (320,136), (1,50), (2,100), (4,200), (8,145), (16,290), (32,324), (64,392), (128,273), (256,112)]
def cubes10 : List (Nat × Nat) := [(15,0), (22,1), (41,2), (74,4), (133,8), (48,3), (272,34), (192,12), (288,68), (320,136), (1,50), (2,100), (4,200), (8,145), (16,290), (32,324), (64,392), (128,273), (256,529), (896,16), (512,224)]
def cubes11 : List (Nat × Nat) := [(15,0), (22,1), (41,2), (74,4), (133,8), (48,3), (272,34), (192,12), (288,68), (320,136), (1,50), (2,100), (4,200), (8,145), (16,290), (32,324), (64,392), (128,273), (256,529), (896,16), (512,224), (1024,515)]

def validCube (n : Nat) (p : Nat × Nat) : Bool :=
  decide (p.1 < 2^n) && decide (p.2 < 2^n) && (p.1 &&& p.2) == 0 &&
  ((List.range n).filter (fun i => ((p.1 ||| p.2) &&& (2^i)) != 0)).length == 4

def covered (cubes : List (Nat × Nat)) (a : Nat) : Bool :=
  cubes.any (fun p => (a &&& p.1) == p.1 && (a &&& p.2) == 0)

def degree (cubes : List (Nat × Nat)) (i : Nat) : Nat :=
  (cubes.filter (fun p => ((p.1 ||| p.2) &&& (2^i)) != 0)).length

def certificate (n m : Nat) (cubes : List (Nat × Nat)) (degrees : List Nat) : Prop :=
  cubes.length = m ∧ cubes.Nodup ∧ cubes.all (validCube n) = true ∧
  ((List.range (2^n)).filter (fun a => !covered cubes a)) = [0] ∧
  (List.range n).map (degree cubes) = degrees

instance certDecidable (n m : Nat) (cubes : List (Nat × Nat)) (degrees : List Nat) :
    Decidable (certificate n m cubes degrees) := by
  unfold certificate
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem certificate9 : certificate 9 20 cubes9 [9,9,9,9,9,9,9,8,9] := by decide
theorem certificate10 : certificate 10 21 cubes10 [9,9,9,9,9,9,9,9,9,3] := by decide
theorem certificate11 : certificate 11 22 cubes11 [10,10,9,9,9,9,9,9,9,4,1] := by decide

#print axioms certificate9
#print axioms certificate10
#print axioms certificate11
end WidthFourPins
