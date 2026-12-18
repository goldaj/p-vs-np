import CubicAbstract
import CubicRankGeometry

namespace CubicFlagGeometry
open CubicAbstract CubicRankGeometry
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Module.Finite (ZMod 2) X]
noncomputable def mb (z : X) (A : Submodule (ZMod 2) X) : Bool :=
  @decide (z ∈ A) (Classical.propDecidable _)
noncomputable def zb (z : X) : Bool := @decide (z = 0) (Classical.propDecidable _)

theorem vertex_flag (z : X) (A : Submodule (ZMod 2) X) :
    vertexOK (rk (⊤ : Submodule (ZMod 2) X)) (rk A) (zb z) (mb z A) = true := by
  classical
  by_cases hz : z=0
  · subst z
    simp [vertexOK, zb, mb]
  have h0 : rk A = 0 → z ∉ A := by
    intro h hMem
    have e : A = ⊥ := Submodule.finrank_eq_zero.mp h
    rw [e] at hMem
    exact hz (by simpa using hMem)
  have ht : rk A = rk (⊤ : Submodule (ZMod 2) X) → z ∈ A := by
    intro h
    have e : A = ⊤ := Submodule.eq_of_le_of_finrank_eq le_top h
    simp [e]
  by_cases ha : z ∈ A
  · have hn : rk A ≠ 0 := fun h => h0 h ha
    simp [vertexOK, zb, mb, hz, ha, hn]
  · have hn : rk A ≠ rk (⊤ : Submodule (ZMod 2) X) := fun h => ha (ht h)
    have hn' : rk A ≠ Module.finrank (ZMod 2) X := by simpa using hn
    simp [vertexOK, zb, mb, hz, ha, hn']

theorem contain_flag (z : X) {A B : Submodule (ZMod 2) X} (hle : A ≤ B) :
    containOK (rk A) (rk B) (mb z A) (mb z B) = true := by
  classical
  by_cases hA : z ∈ A
  · have hB := hle hA
    simp [containOK, mb, hA, hB]
  · by_cases hB : z ∈ B
    · have hne : rk A ≠ rk B := by
        intro h
        have hEq := Submodule.eq_of_le_of_finrank_eq hle h
        exact hA (hEq.symm ▸ hB)
      simp [containOK, mb, hA, hB, hne]
    · simp [containOK, mb, hA, hB]

theorem pair_flag (z : X) (A B : Submodule (ZMod 2) X) :
    pairOK (rk A) (rk B) (rk (A ⊔ B)) (mb z A) (mb z B) (mb z (A ⊔ B)) (zb z) = true := by
  classical
  unfold pairOK
  rw [contain_flag z (le_sup_left : A ≤ A ⊔ B),
      contain_flag z (le_sup_right : B ≤ A ⊔ B)]
  by_cases hz : z = 0
  · simp [zb, hz]
  · by_cases ha : z ∈ A <;> by_cases hb : z ∈ B
    · have hn : rk (A ⊔ B) ≠ rk A + rk B := fun h => hz (pair_zero A B h ha hb)
      simp [zb, mb, hz, ha, hb, hn]
    all_goals simp [zb, mb, hz, ha, hb]

#print axioms vertex_flag
#print axioms pair_flag
theorem direct_flag (A B C : Submodule (ZMod 2) X)
    (hs : A ⊔ B ⊔ C = ⊤) (z : X) :
    (zb z || (rk A + rk B + rk C != rk (⊤ : Submodule (ZMod 2) X)) ||
      !(mb z (A ⊔ B)) || !(mb z (A ⊔ C)) || !(mb z (B ⊔ C))) = true := by
  classical
  by_cases hz : z=0
  · simp [zb,hz]
  by_cases h : rk A + rk B + rk C = rk (⊤ : Submodule (ZMod 2) X)
  · by_cases hab : z ∈ A ⊔ B <;> by_cases hac : z ∈ A ⊔ C <;> by_cases hbc : z ∈ B ⊔ C
    · exact (hz (triple_zero A B C hs h hab hac hbc)).elim
    all_goals simp [zb,mb,hz,h,hab,hac,hbc]
  · have h' : rk A + rk B + rk C ≠ Module.finrank (ZMod 2) X := by simpa using h
    simp [zb,hz,h']

theorem modular_bool (A B C : Submodule (ZMod 2) X) (z : X) :
    ((rk (A ⊔ B) != rk A) || (rk (A ⊔ C) != rk A + rk C) ||
      !(mb z A) || !(mb z (B ⊔ C)) || mb z B) = true := by
  classical
  by_cases hab : rk (A ⊔ B) = rk A
  · by_cases hac : rk (A ⊔ C) = rk A + rk C
    · by_cases ha : z ∈ A <;> by_cases hbc : z ∈ B ⊔ C
      · have hb := modular_flag A B C hab hac ha hbc
        simp [mb, hab, hac, ha, hbc, hb]
      all_goals simp [mb,hab,hac,ha,hbc]
    · simp [hab,hac]
  · simp [hab]

noncomputable def mask (z : X) (A B C : Submodule (ZMod 2) X) : Nat :=
  pack (mb z A) (mb z B) (mb z C) (mb z (A ⊔ B)) (mb z (A ⊔ C)) (mb z (B ⊔ C))

theorem all_flags (A B C : Submodule (ZMod 2) X) (hs : A ⊔ B ⊔ C = ⊤) (z : X) :
    flagOK (rk (⊤ : Submodule (ZMod 2) X)) (rk A) (rk B) (rk C)
       (rk (A ⊔ B)) (rk (A ⊔ C)) (rk (B ⊔ C)) (mask z A B C) (zb z) = true := by
  have H := packing (mb z A) (mb z B) (mb z C) (mb z (A ⊔ B)) (mb z (A ⊔ C)) (mb z (B ⊔ C))
  dsimp only at H
  rcases H with ⟨p,q,r,pq,pr,qr,_⟩
  have hMod := modular_bool A C B z
  rw [sup_comm C B] at hMod
  simp only [flagOK, mask, p,q,r,pq,pr,qr, vertex_flag, pair_flag, direct_flag A B C hs z,
    modular_bool A B C z, hMod, Bool.true_and, Bool.and_true]

#print axioms all_flags
theorem subspace_certificate (A B C : Submodule (ZMod 2) X)
    (hs : A ⊔ B ⊔ C = ⊤) (z : X)
    (hd : rk (⊤ : Submodule (ZMod 2) X)=3 ∨ rk (⊤ : Submodule (ZMod 2) X)=4)
    (ha : rk A ≤ 3) (hb : rk B ≤ rk A) (hc : rk C ≤ rk B) :
    let a := rk A; let b := rk B; let c := rk C
    let m := mask z A B C
    let q := score a b c (rk (A ⊔ B)) (rk (A ⊔ C)) (rk (B ⊔ C)) m (zb z)
    if rk (⊤ : Submodule (ZMod 2) X)=4 then q≤28 else
      q≤34 ∨ (q=38 ∧ a=3 ∧ b=1 ∧ c=0 ∧ zb z=false ∧ m=59) ∨
      (q=50 ∧ a=3 ∧ b=0 ∧ c=0 ∧ zb z=true ∧ m=63) := by
  have H := rank_conditions A B C hs
  dsimp only at H
  rcases H with ⟨⟨aAB,_,aAC,_,bBC,_⟩,⟨abMax,acMax,bcMax⟩,⟨abD,acD,bcD⟩,
    ⟨dAB,dAC,dBC⟩,⟨da,db,dc⟩⟩
  have hD : dimOK (rk (⊤ : Submodule (ZMod 2) X)) (rk A) (rk B) (rk C)
       (rk (A ⊔ B)) (rk (A ⊔ C)) (rk (B ⊔ C)) = true := by
    exact decide_eq_true ⟨ha,hb,hc,aAB,abMax,aAC,acMax,bBC,bcMax,dAB,dAC,dBC,da,db,dc⟩
  have hp := packing (mb z A) (mb z B) (mb z C) (mb z (A ⊔ B)) (mb z (A ⊔ C)) (mb z (B ⊔ C))
  dsimp only at hp
  rcases hp with ⟨_,_,_,_,_,_,hm⟩
  exact certificate _ _ _ _ _ _ _ _ _ hd ha hb hc abD acD bcD hm hD (all_flags A B C hs z)

#print axioms subspace_certificate
end CubicFlagGeometry
