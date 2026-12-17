import Std
namespace FullStarDefect
def chooseTwo (t : Nat) : Nat := t * (t - 1) / 2
def defect (t : Nat) : Int :=
  (Int.ofNat (chooseTwo t - 1)) - (2 * Int.ofNat t - 4)

theorem finiteDefect : ∀ t : Fin 64,
    0 ≤ defect t.val ∧
    (defect t.val = 0 ↔ t.val = 2 ∨ t.val = 3) ∧
    (13 ≤ t.val → 55 ≤ defect t.val) := by decide

theorem perShore (cA cB d A B : Int)
    (hA : cA = 5330 + A) (hB : cB = 5330 + B)
    (hstar : 4*cB + 2*d ≤ 64*251 + cA) :
    2*d ≤ 74+A-4*B := by omega

theorem sharedBudget (dA dB A B : Int)
    (hA : 2*dA ≤ 74+A-4*B) (hB : 2*dB ≤ 74+B-4*A) :
    2*(dA+dB) ≤ 148-3*(A+B) := by omega

theorem noHighCodegree (t : Fin 64) (dA A B : Int)
    (hA : A ≤ 18) (hB : 0 ≤ B)
    (hstar : 2*dA ≤ 74+A-4*B) (hdom : defect t.val ≤ dA) :
    t.val ≤ 12 := by
  by_cases ht : t.val ≤ 12
  · exact ht
  · have hh : 13 ≤ t.val := by omega
    have hn := (finiteDefect t).2.2 hh
    omega

#print axioms finiteDefect
#print axioms perShore
#print axioms sharedBudget
#print axioms noHighCodegree
end FullStarDefect
