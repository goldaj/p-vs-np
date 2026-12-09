import Std
namespace PvsNP
namespace ThreeXor

def parity (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

/-- A clause is false only at its designated forbidden triple. -/
def holdsAgainst (x y z a b c : Bool) : Prop := ¬ (x=a ∧ y=b ∧ z=c)

theorem exactCnf (x y z charge : Bool) :
    (∀ a b c : Bool, parity a b c ≠ charge → holdsAgainst x y z a b c) ↔
      parity x y z = charge := by
  constructor
  · intro h
    by_cases hgood : parity x y z = charge
    · exact hgood
    · exact False.elim (h x y z hgood ⟨rfl,rfl,rfl⟩)
  · intro h a b c hbad heq
    obtain ⟨ha,hb,hc⟩ := heq
    exact hbad (ha ▸ hb ▸ hc ▸ h)

#print axioms exactCnf
end ThreeXor
end PvsNP
