import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FinCases

namespace CubicBlocks
abbrev K := ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev V := Fin 9 → K

def block (i : Fin 9) : Fin 3 := ⟨i.val / 3, by omega⟩
abbrev Free (s : Finset (Fin 3)) := {i : Fin 9 // block i ∉ s}

def embed (s : Finset (Fin 3)) : (Free s → K) →ₗ[K] V where
  toFun f i := if h : block i ∉ s then f ⟨i,h⟩ else 0
  map_add' f g := by
    funext i
    by_cases h : block i ∈ s <;> simp [h]
  map_smul' c f := by
    funext i
    by_cases h : block i ∈ s <;> simp [h]

theorem embed_injective (s : Finset (Fin 3)) : Function.Injective (embed s) := by
  intro f g h
  funext i
  have hi := congrFun h i.val
  simpa [embed,i.property] using hi

def zeroSpace (s : Finset (Fin 3)) : Submodule K V := (embed s).range

theorem mem_zeroSpace (s : Finset (Fin 3)) (x : V) :
    x ∈ zeroSpace s ↔ ∀ i : Fin 9, block i ∈ s → x i = 0 := by
  change x ∈ (embed s).range ↔ _
  constructor
  · intro h i hi
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp h
    simp [embed,hi]
  · intro h
    apply LinearMap.mem_range.mpr
    refine ⟨fun i => x i.val, ?_⟩
    funext i
    by_cases hi : block i ∈ s
    · simp [embed,hi,h i hi]
    · simp [embed,hi]

theorem zeroSpace_rank (s : Finset (Fin 3)) :
    Module.finrank K (zeroSpace s) = Fintype.card (Free s) := by
  have h := (LinearEquiv.ofInjective (embed s) (embed_injective s)).finrank_eq
  exact h.symm.trans (Module.finrank_fintype_fun_eq_card (R := K))

theorem zeroSpace_inter (s t : Finset (Fin 3)) :
    zeroSpace (s ∪ t) = zeroSpace s ⊓ zeroSpace t := by
  ext x
  simp only [Submodule.mem_inf, mem_zeroSpace, Finset.mem_union, or_imp, forall_and]

theorem zeroSpace_sup (s t : Finset (Fin 3)) :
    zeroSpace (s ∩ t) = zeroSpace s ⊔ zeroSpace t := by
  classical
  ext x
  constructor
  · intro h
    let a : V := fun i => if block i ∈ s then 0 else x i
    let b : V := fun i => if block i ∈ s then x i else 0
    have hA : a ∈ zeroSpace s := (mem_zeroSpace s a).2 (by intro i hi; simp [a,hi])
    have hB : b ∈ zeroSpace t := (mem_zeroSpace t b).2 (by
      intro i hi
      by_cases hj : block i ∈ s
      · have hz := (mem_zeroSpace (s ∩ t) x).1 h i (Finset.mem_inter.mpr ⟨hj,hi⟩)
        simp [b,hj,hz]
      · simp [b,hj])
    apply Submodule.mem_sup.mpr
    refine ⟨a,hA,b,hB,?_⟩
    funext i
    by_cases hi : block i ∈ s <;> simp [a,b,hi]
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    apply (mem_zeroSpace (s ∩ t) (a+b)).2
    intro i hi
    obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hi
    have h1 := (mem_zeroSpace s a).1 ha i hs
    have h2 := (mem_zeroSpace t b).1 hb i ht
    simp [h1,h2]

theorem range_restrict {W : Type*} [AddCommGroup W] [Module K W]
    (q : V →ₗ[K] W) (s : Finset (Fin 3)) :
    (q.comp (zeroSpace s).subtype).range = (zeroSpace s).map q := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp h
    exact Submodule.mem_map.mpr ⟨x.val,x.property,hx⟩
  · intro h
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp h
    exact LinearMap.mem_range.mpr ⟨⟨x,hx⟩,he⟩

theorem rank_single (i : Fin 3) : Module.finrank K (zeroSpace {i}) = 6 := by
  rw [zeroSpace_rank]
  fin_cases i <;> decide

theorem rank_double (i j : Fin 3) (hne : i ≠ j) :
    Module.finrank K (zeroSpace {i,j}) = 3 := by
  rw [zeroSpace_rank]
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem rank_triple : Module.finrank K (zeroSpace (Finset.univ : Finset (Fin 3))) = 0 := by
  rw [zeroSpace_rank]
  decide

#print axioms zeroSpace_rank
#print axioms zeroSpace_sup
#print axioms rank_double
end CubicBlocks
