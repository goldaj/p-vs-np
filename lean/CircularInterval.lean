import Std
namespace PvsNP
namespace CircularInterval

def gap (a b : Bool) : Nat := if a = b then 0 else 1

def fromBit : Bool → List Bool → Nat
  | _, [] => 0
  | prev, b :: bs => gap prev b + fromBit b bs

def lastBit : Bool → List Bool → Bool
  | prev, [] => prev
  | _, b :: bs => lastBit b bs

def ringCut (xs : List Bool) : Nat := fromBit (lastBit false xs) xs

def mask (a b : Nat) : List Bool := List.replicate a true ++ List.replicate b false

theorem sameRun (b : Bool) (n : Nat) (tail : List Bool) :
    fromBit b (List.replicate n b ++ tail) = fromBit b tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, fromBit, gap, ih]

theorem sameLast (b : Bool) (n : Nat) (tail : List Bool) :
    lastBit b (List.replicate n b ++ tail) = lastBit b tail := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, lastBit] using ih

theorem finalFalse (p : Bool) (a b : Nat) :
    lastBit p (mask a (b+1)) = false := by
  induction a generalizing p with
  | zero =>
    change lastBit p (List.replicate (b+1) false) = false
    simpa [List.replicate_succ, lastBit] using sameLast false b []
  | succ a ih =>
    change lastBit p (List.replicate (a+1) true ++ List.replicate (b+1) false) = false
    simp only [List.replicate_succ, List.cons_append, lastBit]
    exact ih true

/-- A nonempty proper run on a binary cycle has two crossing edges;
the boundary seam is included by using the last bit as predecessor. -/
theorem ringInterval (a b : Nat) : ringCut (mask (a+1) (b+1)) = 2 := by
  rw [ringCut, finalFalse]
  change fromBit false (List.replicate (a+1) true ++ List.replicate (b+1) false) = 2
  rw [List.replicate_succ, List.cons_append, fromBit, sameRun]
  rw [List.replicate_succ, fromBit]
  have h := sameRun false b []
  simp only [List.append_nil, fromBit] at h
  simp [gap, h]

def rungCost : List Bool → List Bool → Nat
  | a :: as, b :: bs => gap a b + rungCost as bs
  | _, _ => 0

def railCut (x y : List Bool) : Nat := ringCut x + ringCut y + rungCost x y

theorem rungSelf (x : List Bool) : rungCost x x = 0 := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [rungCost, gap, ih]

theorem alignedInterval (a b : Nat) :
    railCut (mask (a+1) (b+1)) (mask (a+1) (b+1)) = 4 := by
  simp [railCut, ringInterval, rungSelf]

#print axioms ringInterval
#print axioms alignedInterval
end PvsNP.CircularInterval
