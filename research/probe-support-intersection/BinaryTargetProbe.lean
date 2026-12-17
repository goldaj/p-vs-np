import Std
namespace BinaryTargetProbe
def gf4mul (a b : Nat) : Nat :=
  (#[0,0,0,0, 0,1,2,3, 0,2,3,1, 0,3,1,2] : Array Nat).getD (4*a+b) 0

def firstProbe (a b c d : Nat) : Nat :=
  Nat.xor (Nat.xor (gf4mul 1 (gf4mul a 1)) (gf4mul 1 (gf4mul b 0)))
          (Nat.xor (gf4mul 0 (gf4mul c 1)) (gf4mul 0 (gf4mul d 0)))

def offDiagonal (u0 u1 : Nat) : Nat :=
  Nat.xor (gf4mul 1 (gf4mul u0 0)) (gf4mul 3 (gf4mul u1 2))

def secondOutput (u0 u1 : Nat) : Nat :=
  Nat.xor (gf4mul 0 (gf4mul u0 0)) (gf4mul 2 (gf4mul u1 2))

theorem nonzeroDeterminant : Not (gf4mul 1 2 = 0) := by decide

theorem firstProbeReadsBinaryTarget :
    forall a b c d : Fin 4, firstProbe a.val b.val c.val d.val = a.val := by decide

theorem zeroSecondDiagonal :
    forall u v : Fin 4, offDiagonal u.val v.val = 0 ->
      v.val = 0 /\ secondOutput u.val v.val = 0 := by decide

#print axioms nonzeroDeterminant
#print axioms firstProbeReadsBinaryTarget
#print axioms zeroSecondDiagonal
end BinaryTargetProbe
