import Std

namespace TallyCarrySave

def bit (a : Bool) : Nat := if a then 1 else 0
def sumBit (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c
def carryBit (a b c : Bool) : Bool := (a && b) || (Bool.xor a b && c)

theorem column (a b c : Bool) :
    bit a + bit b + bit c = bit (sumBit a b c) + 2 * bit (carryBit a b c) := by
  cases a <;> cases b <;> cases c <;> decide

def evalWord : List Bool → Nat
  | [] => 0
  | b :: bs => bit b + 2 * evalWord bs

def Triple := Bool × Bool × Bool

theorem packed (xs : List Triple) :
    evalWord (xs.map (fun x => x.1)) +
      evalWord (xs.map (fun x => x.2.1)) +
      evalWord (xs.map (fun x => x.2.2)) =
    evalWord (xs.map (fun x => sumBit x.1 x.2.1 x.2.2)) +
      2 * evalWord (xs.map (fun x => carryBit x.1 x.2.1 x.2.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, evalWord]
    have h := column x.1 x.2.1 x.2.2
    omega

theorem signedRepresentative (a b T P : Nat) (ha : a ≤ T) (hb : b ≤ T)
    (wide : 2 * T < P) :
    (b + (P - 1 - a) + (T + 1)) % P = T + b - a := by
  have E : b + (P - 1 - a) + (T + 1) = P + (T + b - a) := by omega
  rw [E, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem depth27Regular (p B k L a : Nat) (hp : p ≤ 2*a) (hB : B ≤ a+1)
    (hL : k+a ≤ L) (hk : 1 ≤ k) (h5 : 5 ≤ L) :
    3*p+19*B+5*k+10 ≤ 27*L := by omega

theorem depth27Power (p B k L a : Nat) (hp : p ≤ 2*a) (hB : B ≤ a+2)
    (hL : k+a+1 ≤ L) (hk : 1 ≤ k) (h2 : 2 ≤ L) :
    3*p+19*B+5*k+10 ≤ 27*L := by omega

#print axioms column
#print axioms packed
#print axioms signedRepresentative
#print axioms depth27Regular
#print axioms depth27Power
end TallyCarrySave
