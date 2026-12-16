import Std

def splitOld (v s b : Bool) : Bool := !v || s || b
def splitNew (v s b y : Bool) : Bool :=
  (!v || s || y) && (!y || s || b)

theorem splitProjection (v s b : Bool) :
    splitOld v s b =
      (splitNew v s b false || splitNew v s b true) := by
  cases v <;> cases s <;> cases b <;> decide

theorem splitAtPinnedZero (y : Bool) :
    splitNew false false false y = !y := by
  cases y <;> decide

#print axioms splitProjection
#print axioms splitAtPinnedZero
