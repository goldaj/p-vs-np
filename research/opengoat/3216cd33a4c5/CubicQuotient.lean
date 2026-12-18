import Std
namespace CubicQuotient
def sub3 : List Nat := [1,3,5,9,15,17,33,51,65,85,105,129,153,165,195,255]
def sub4 : List Nat := [1,3,5,9,15,17,33,51,65,85,105,129,153,165,195,255,257,513,771,1025,1285,1545,2049,2313,2565,3075,3855,4097,4369,4641,5185,6273,8193,8481,8721,9345,10305,12291,13107,15555,16385,16705,17025,17425,18465,20485,21845,23205,24585,26265,26985,32769,33153,33345,33825,34833,36873,38505,39321,40965,42405,43605,49155,50115,52275,61455]
def span3 (a b c : Nat) : Nat :=
  [0,a,b,c,a ^^^ b,a ^^^ c,b ^^^ c,a ^^^ b ^^^ c].foldl (fun w x => w ||| (1 <<< x)) 0
def verifyInventory (n : Nat) (L : List Nat) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b =>
    (List.range n).all fun c => L.contains (span3 a b c)
def bits (n m : Nat) : List Nat := (List.range n).filter m.testBit
def qsum (n a b : Nat) : Nat :=
  (bits n a).foldl (fun w x => (bits n b).foldl (fun z y => z ||| (1 <<< (x ^^^ y))) w) 0
def size (n m : Nat) : Nat := (bits n m).length
def score (n a b c ab ac bc z : Nat) : Int :=
  let v (k m : Nat) : Int := if m.testBit z then Int.ofNat (k / size n m) else 0
  (if z == 0 then 4 else 0) - v 16 a - v 16 b - v 16 c + v 64 ab + v 64 ac + v 64 bc
def prepared (n a : Nat) (L : List Nat) : List (Nat × Nat) :=
  (L.filter fun b => size n b ≤ size n a).map fun b => (b,qsum n a b)
def r4 (a : Nat) (ys : List Nat) : Bool :=
  let rows := prepared 16 a sub4
  rows.all fun (b,ab) => rows.all fun (c,ac) =>
    if qsum 16 ab c != 65535 then true
    else
      let bc := qsum 16 b c
      ys.all fun z => decide (score 16 a b c ab ac bc z ≤ 28)
def r3 (a : Nat) (ys : List Nat) : Bool :=
  let rows := prepared 8 a sub3
  rows.all fun (b,ab) => rows.all fun (c,ac) =>
    if qsum 8 ab c != 255 then true
    else
      let bc := qsum 8 b c
      ys.all fun z =>
        let q := score 8 a b c ab ac bc z
        decide (q ≤ 36 ∨
          (q = 38 ∧ a = 255 ∧ z ≠ 0 ∧
            ((b = 1 ∧ c = (1 ||| (1 <<< z))) ∨ (c = 1 ∧ b = (1 ||| (1 <<< z))))) ∨
          (q = 50 ∧ a = 255 ∧ b = 1 ∧ c = 1 ∧ z = 0))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem inventory3 : verifyInventory 8 sub3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem inventory4 : verifyInventory 16 sub4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem quotient3 :
    r3 1 [0,1] = true ∧ r3 3 [0,1,2] = true ∧
    r3 15 [0,1,4] = true ∧ r3 255 [0,1] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem quotient4 :
    r4 1 [0,1] = true ∧ r4 3 [0,1,2] = true ∧
    r4 15 [0,1,4] = true ∧ r4 255 [0,1,8] = true := by decide +kernel
#print axioms inventory3
#print axioms inventory4
#print axioms quotient3
#print axioms quotient4
end CubicQuotient
