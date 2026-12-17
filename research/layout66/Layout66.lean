import Std

abbrev V := Int × Int × Int
def W (a : V) : V := (0, a.2.1, a.2.2)
def D (a : V) : V := (a.1, a.1 + a.2.1, a.2.2)
def x : V := (1, 0, 0)
def y : V := (1, -1, 0)
def score (a b : V) : Int := a.1 * b.1 + a.2.2 * b.2.2
def power (f : V → V) : Nat → V → V
  | 0, a => a
  | n+1, a => f (power f n a)

theorem layout66Numbers :
    score x y = 1 ∧ W x = (0, 0, 0) ∧ W (D x) = (0, 1, 0) ∧
    W (D y) = (0, 0, 0) ∧ D (W x) = (0, 0, 0) := by decide

def checks (f : V → V) : Bool :=
  (List.range 9).all (fun n => decide (score (power f (n+1) x) (power f (n+1) y) = 0))

theorem allRequestedPowers :
    checks W = true ∧ checks (fun a => W (D a)) = true ∧ checks (fun a => D (W a)) = true := by
  decide

#print axioms layout66Numbers
#print axioms allRequestedPowers
