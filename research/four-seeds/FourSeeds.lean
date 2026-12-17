import Std

abbrev T := Nat × Nat × Nat
abbrev TripleList := List T
def triples : TripleList := [(0,2,4),(1,3,4),(0,3,5)]
def grid : TripleList :=
  ([0,1] : List Nat).flatMap (fun a =>
    ([2,3] : List Nat).flatMap (fun b =>
      ([4,5] : List Nat).map (fun c => (a,b,c))))
def ab (a b : Nat) : Bool := triples.any (fun t => (t.1 == a) && (t.2.1 == b))
def ac (a c : Nat) : Bool := triples.any (fun t => (t.1 == a) && (t.2.2 == c))
def bc (b c : Nat) : Bool := triples.any (fun t => (t.2.1 == b) && (t.2.2 == c))
def closure : TripleList := grid.filter (fun t =>
  ab t.1 t.2.1 && ac t.1 t.2.2 && bc t.2.1 t.2.2)
def weight (i : Nat) : Nat := if i == 0 || i == 3 || i == 4 then 1 else 0
def weight2 (t : T) : Nat := weight t.1 + weight t.2.1 + weight t.2.2

theorem closureAndWeight :
    closure = [(0,2,4),(0,3,4),(0,3,5),(1,3,4)] ∧
    triples.all (fun t => weight2 t == 2) = true ∧ weight2 (0,3,4) = 3 := by decide

theorem noSharedEdgeOrder (a b c : Nat)
    (h1 : a > b ∧ a > c) (h2 : b > a ∧ b > c) (_h3 : c > a ∧ c > b) : False := by
  omega

theorem forcedHalfScaled (a1 a2 b1 b2 c1 c2 : Int)
    (h1 : a1+b1+c1=2) (h2 : a2+b2+c1=2) (h3 : a1+b2+c2=2)
    (z1 : a2=0) (z2 : b1=0) (z3 : c2=0) :
    a1=1 ∧ b2=1 ∧ c1=1 := by omega

#print axioms closureAndWeight
#print axioms noSharedEdgeOrder
#print axioms forcedHalfScaled
