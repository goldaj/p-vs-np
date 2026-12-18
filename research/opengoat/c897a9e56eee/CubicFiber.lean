import Std
set_option maxHeartbeats 0

namespace ThreeCubicAux

def cubic3 (q l x : Nat) (c : Bool) : Bool :=
  let a := x.testBit 0
  let b := x.testBit 1
  let d := x.testBit 2
  Bool.xor c (Bool.xor (a && b && d)
    (Bool.xor (q.testBit 0 && a && b)
     (Bool.xor (q.testBit 1 && a && d)
      (Bool.xor (q.testBit 2 && b && d)
       (Bool.xor (l.testBit 0 && a)
        (Bool.xor (l.testBit 1 && b) (l.testBit 2 && d)))))))

def maskOf (a b c : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

def uniqueExtremeLinear (q : Nat) : Nat :=
  let a := q.testBit 0
  let b := q.testBit 1
  let c := q.testBit 2
  maskOf (a && b) (a && c) (b && c)

def fiberWeight (q l : Nat) (c : Bool) : Nat :=
  ((List.range 8).filter (fun x => cubic3 q l x c)).length

theorem fiber_weight_table :
    (List.range 8).all (fun q =>
      (List.range 8).all (fun l =>
        [false, true].all (fun c =>
          let w := fiberWeight q l c
          ((w == 1 || w == 7) == (l == uniqueExtremeLinear q)) &&
          (w == 1 || w == 3 || w == 5 || w == 7)))) = true := by
  decide

theorem varying_fiber_lower_bound (extreme ordinary : Nat)
    (h : extreme + ordinary = 64) (he : extreme ≤ 32) :
    128 ≤ extreme + 3 * ordinary := by
  omega

theorem reduce_complement_limit (m : Nat) (h : 64 + 6 * m < 96) :
    m ≤ 5 := by
  omega

#print axioms fiber_weight_table
#print axioms varying_fiber_lower_bound
#print axioms reduce_complement_limit

end ThreeCubicAux

