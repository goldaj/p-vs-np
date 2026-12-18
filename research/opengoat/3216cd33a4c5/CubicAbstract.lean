import Std
namespace CubicAbstract
def bits (m : Nat) (i : Nat) : Bool := m.testBit i
def dimOK (d a b c ab ac bc : Nat) : Bool :=
  decide (a ≤ 3 ∧ b ≤ a ∧ c ≤ b ∧
    a ≤ ab ∧ ab ≤ a+b ∧ a ≤ ac ∧ ac ≤ a+c ∧ b ≤ bc ∧ bc ≤ b+c ∧
    d ≤ ab+c ∧ d ≤ ac+b ∧ d ≤ bc+a ∧ d+a ≤ ab+ac ∧ d+b ≤ ab+bc ∧ d+c ≤ ac+bc)
def vertexOK (d r : Nat) (z0 p : Bool) : Bool :=
  if z0 then p else (r != 0 || !p) && (r != d || p)
def containOK (a ab : Nat) (p q : Bool) : Bool := (!p || q) && (a != ab || p == q)
def pairOK (a b ab : Nat) (p q pq z0 : Bool) : Bool :=
  containOK a ab p pq && containOK b ab q pq &&
    (z0 || ab != a+b || !p || !q)
def flagOK (d a b c ab ac bc m : Nat) (z0 : Bool) : Bool :=
  let p:=bits m 0; let q:=bits m 1; let r:=bits m 2
  let pq:=bits m 3; let pr:=bits m 4; let qr:=bits m 5
  vertexOK d a z0 p && vertexOK d b z0 q && vertexOK d c z0 r &&
  vertexOK d ab z0 pq && vertexOK d ac z0 pr && vertexOK d bc z0 qr &&
  pairOK a b ab p q pq z0 && pairOK a c ac p r pr z0 && pairOK b c bc q r qr z0 &&
  (z0 || a+b+c != d || !pq || !pr || !qr) &&
  (ab != a || ac != a+c || !p || !qr || q) &&
  (ac != a || ab != a+b || !p || !qr || r)
def term (base dim : Nat) (p : Bool) : Int := if p then Int.ofNat (base / 2^dim) else 0
def score (a b c ab ac bc m : Nat) (z0 : Bool) : Int :=
  (if z0 then 4 else 0) - term 16 a (bits m 0) - term 16 b (bits m 1) - term 16 c (bits m 2) +
    term 64 ab (bits m 3) + term 64 ac (bits m 4) + term 64 bc (bits m 5)
def check (d a : Nat) : Bool :=
  (List.range (a+1)).all fun b => (List.range (b+1)).all fun c =>
  (List.range (d+1)).all fun ab => (List.range (d+1)).all fun ac =>
  (List.range (d+1)).all fun bc =>
    if !dimOK d a b c ab ac bc then true else
    [false,true].all fun z0 => (List.range 64).all fun m =>
      if !flagOK d a b c ab ac bc m z0 then true else
      let q:=score a b c ab ac bc m z0
      if d == 4 then decide (q ≤ 28) else
        decide (q ≤ 34 ∨
          (q=38 ∧ a=3 ∧ b=1 ∧ c=0 ∧ z0=false ∧ m=59) ∨
          (q=50 ∧ a=3 ∧ b=0 ∧ c=0 ∧ z0=true ∧ m=63))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem dim3 : check 3 0 = true ∧ check 3 1 = true ∧ check 3 2 = true ∧ check 3 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem dim4 : check 4 0 = true ∧ check 4 1 = true ∧ check 4 2 = true ∧ check 4 3 = true := by decide +kernel
theorem certificate
    (d a b c ab ac bc m : Nat) (z0 : Bool)
    (hd : d=3 ∨ d=4) (ha : a≤3) (hb : b≤a) (hc : c≤b)
    (hab : ab≤d) (hac : ac≤d) (hbc : bc≤d) (hm : m<64)
    (hD : dimOK d a b c ab ac bc = true)
    (hF : flagOK d a b c ab ac bc m z0 = true) :
    let q := score a b c ab ac bc m z0
    if d=4 then q≤28 else
      q≤34 ∨ (q=38 ∧ a=3 ∧ b=1 ∧ c=0 ∧ z0=false ∧ m=59) ∨
      (q=50 ∧ a=3 ∧ b=0 ∧ c=0 ∧ z0=true ∧ m=63) := by
  have ha' : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  have H : check d a = true := by
    rcases hd with hd'|hd' <;> subst d
    · rcases ha' with h|h|h|h <;> subst a
      · exact dim3.1
      · exact dim3.2.1
      · exact dim3.2.2.1
      · exact dim3.2.2.2
    · rcases ha' with h|h|h|h <;> subst a
      · exact dim4.1
      · exact dim4.2.1
      · exact dim4.2.2.1
      · exact dim4.2.2.2
  unfold check at H
  have Hb := List.all_eq_true.mp H b (List.mem_range.mpr (by omega))
  have Hc := List.all_eq_true.mp Hb c (List.mem_range.mpr (by omega))
  have Hab := List.all_eq_true.mp Hc ab (List.mem_range.mpr (by omega))
  have Hac := List.all_eq_true.mp Hab ac (List.mem_range.mpr (by omega))
  have Hbc := List.all_eq_true.mp Hac bc (List.mem_range.mpr (by omega))
  simp only [hD, Bool.not_true, Bool.false_eq_true, if_false] at Hbc
  have Hz := List.all_eq_true.mp Hbc z0 (by cases z0 <;> simp)
  have Hm := List.all_eq_true.mp Hz m (List.mem_range.mpr hm)
  simpa [hF] using Hm

#print axioms certificate
#print axioms dim3
#print axioms dim4
def pack (p q r pq pr qr : Bool) : Nat :=
  p.toNat + 2*q.toNat + 4*r.toNat + 8*pq.toNat + 16*pr.toNat + 32*qr.toNat

theorem packing (p q r pq pr qr : Bool) :
    let m:=pack p q r pq pr qr
    bits m 0 = p ∧ bits m 1 = q ∧ bits m 2 = r ∧ bits m 3 = pq ∧
    bits m 4 = pr ∧ bits m 5 = qr ∧ m < 64 := by
  cases p <;> cases q <;> cases r <;> cases pq <;> cases pr <;> cases qr <;> decide

#print axioms packing
end CubicAbstract

