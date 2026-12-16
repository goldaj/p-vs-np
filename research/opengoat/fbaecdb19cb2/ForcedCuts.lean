import Init

/- Adaptive multiplicity in a labelled projection. Each surviving history
   supplies a label vector satisfying F on the lost edges. A bridge cut
   determines the next answer from a subset of earlier answers. -/
namespace ForcedCuts

variable {E : Type}

def parity (x : E → Bool) : List E → Bool
  | [] => false
  | i :: is => x i ^^ parity x is

theorem sameParity {x y : E → Bool} {s : List E}
    (h : ∀ i ∈ s, x i = y i) : parity x s = parity y s := by
  induction s with
  | nil => rfl
  | cons i is ih =>
    simp only [parity]
    rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]

abbrev Record (E : Type) := List (E × Bool)
abbrev Family (E : Type) := (E → Bool) → Prop

def agrees (r : Record E) (x : E → Bool) : Prop :=
  ∀ i b, (i,b) ∈ r → x i = b

/-- Summing the equations on one shore determines a bit up to previously
    recorded bits. The shore can be different at each occurrence. -/
def cut (F : Family E) (r : Record E) (i : E) : Prop :=
  ∃ (s : List E) (b : Bool),
    (∀ j ∈ s, ∃ t, (j,t) ∈ r) ∧
    ∀ x, F x → (x i ^^ parity x s) = b

/-- For a cut, record the lost edges at each vertex and their prescribed XOR. -/
abbrev Row (E : Type) := List E × Bool

def incidences : List (Row E) → List E
  | [] => []
  | v :: vs => v.1 ++ incidences vs

def demand : List (Row E) → Bool
  | [] => false
  | v :: vs => v.2 ^^ demand vs

theorem joinParity (x : E → Bool) (a b : List E) :
    parity x (a ++ b) = (parity x a ^^ parity x b) := by
  induction a with
  | nil => simp [parity]
  | cons i is ih =>
    simp only [List.cons_append, parity, ih]
    cases x i <;> cases parity x is <;> cases parity x b <;> rfl

theorem reorder (x : E → Bool) {a b : List E} (p : a.Perm b) :
    parity x a = parity x b := by
  induction p with
  | nil => rfl
  | cons i _ ih => simp only [parity, ih]
  | swap i j is =>
    simp only [parity]
    cases x i <;> cases x j <;> cases parity x is <;> rfl
  | trans _ _ l r => exact l.trans r

theorem aggregate {x : E → Bool} {rows : List (Row E)}
    (ok : ∀ v ∈ rows, parity x v.1 = v.2) :
    parity x (incidences rows) = demand rows := by
  induction rows with
  | nil => rfl
  | cons v vs ih =>
    simp only [incidences, demand, joinParity, ok v (by simp)]
    rw [ih (fun u hu => ok u (by simp [hu]))]

/-- Every internal edge occurs twice and cancels. Once these occurrences
    are removed, the only crossing edge outside the record is i. -/
def shore (F : Family E) (r : Record E) (i : E) : Prop :=
  ∃ (rows : List (Row E)) (old inner : List E),
    (∀ j ∈ old, ∃ t, (j,t) ∈ r) ∧
    (incidences rows).Perm (i :: (old ++ (inner ++ inner))) ∧
    ∀ x, F x → ∀ v ∈ rows, parity x v.1 = v.2

theorem cutOfShore {F : Family E} {r : Record E} {i : E} (sep : shore F r i) :
    cut F r i := by
  obtain ⟨rows, old, inner, seen, p, law⟩ := sep
  refine ⟨old, demand rows, seen, ?_⟩
  intro x fx
  have eq := aggregate (law x fx)
  rw [reorder x p] at eq
  simp only [parity, joinParity] at eq
  cases h : parity x inner <;> simp [h] at eq <;> exact eq

theorem forced {F : Family E} {r : Record E} {i : E} (sep : cut F r i)
    {x y : E → Bool} (fx : F x) (fy : F y) (ax : agrees r x) (ay : agrees r y) :
    x i = y i := by
  obtain ⟨s, b, old, law⟩ := sep
  have eq : parity x s = parity y s := by
    apply sameParity
    intro j hj
    obtain ⟨c, hc⟩ := old j hj
    exact (ax j c hc).trans (ay j c hc).symm
  have h := (law x fx).trans (law y fy).symm
  rw [eq] at h
  cases hx : x i <;> cases hy : y i <;> cases hp : parity y s <;>
    simp_all

inductive Tree (E : Type)
  | miss
  | leaf (x : E → Bool)
  | ask (i : E) (left right : Tree E)

def hits : Tree E → Nat
  | .miss => 0
  | .leaf _ => 1
  | .ask _ l r => hits l + hits r

/-- In the graph application C counts components of the lost-edge graph
    with the recorded edges deleted. Its value at any target leaf is B. -/
def Valid (F : Family E) (C : List E → Nat) (B : Nat) :
    Tree E → Record E → Nat → Prop
  | .miss, _, _ => True
  | .leaf x, r, n => n = 0 ∧ C (r.map Prod.fst) = B ∧ F x ∧ agrees r x
  | .ask i l h, r, n =>
    let a := C (r.map Prod.fst)
    let b := C (i :: r.map Prod.fst)
    ∃ k, n = k+1 ∧ (b = a ∨ (b = a+1 ∧ shore F r i)) ∧
      Valid F C B l ((i,false) :: r) k ∧ Valid F C B h ((i,true) :: r) k

variable {F : Family E} {C : List E → Nat} {B : Nat}
    {t : Tree E} {r : Record E} {n : Nat}

theorem extend {i : E} {v : Bool} {x : E → Bool}
    (a : agrees ((i,v) :: r) x) : x i = v ∧ agrees r x :=
  ⟨a i v (by simp), fun j b m => a j b (List.mem_cons_of_mem _ m)⟩

theorem witness (ok : Valid F C B t r n) (live : 0 < hits t) :
    ∃ x, F x ∧ agrees r x := by
  induction t generalizing r n with
  | miss => simp [hits] at live
  | leaf x =>
    simp only [Valid] at ok
    exact ⟨x, ok.2.2⟩
  | ask i l h il ih =>
    simp only [Valid] at ok
    obtain ⟨k, _, _, vl, vh⟩ := ok
    simp only [hits] at live
    by_cases hl : 0 < hits l
    · obtain ⟨x, fx, ax⟩ := il vl hl
      exact ⟨x, fx, (extend ax).2⟩
    · obtain ⟨x, fx, ax⟩ := ih vh (by omega)
      exact ⟨x, fx, (extend ax).2⟩

theorem multiplicity (ok : Valid F C B t r n) :
    hits t * 2^B ≤ 2^(n + C (r.map Prod.fst)) := by
  induction t generalizing r n with
  | miss => simp [hits]
  | leaf x =>
    simp only [Valid] at ok
    simp [hits, ok.1, ok.2.1]
  | ask i l h il ih =>
    simp only [Valid] at ok
    obtain ⟨k, rfl, step, vl, vh⟩ := ok
    have le := il vl
    have he := ih vh
    simp only [List.map_cons] at le he
    simp only [hits, Nat.add_mul]
    rcases step with same | ⟨inc, sep⟩
    · rw [same] at le he
      rw [show k+1+C (List.map Prod.fst r) = k+C (List.map Prod.fst r)+1 by omega,
          Nat.pow_succ]
      omega
    · rw [inc, ← Nat.add_assoc, Nat.add_right_comm k] at le he
      by_cases hl : 0 < hits l
      · have dead : hits h = 0 := by
          apply Classical.byContradiction
          intro ng
          obtain ⟨x, fx, ax⟩ := witness vl hl
          obtain ⟨y, fy, ay⟩ := witness vh (by omega)
          have contra := forced (cutOfShore sep) fx fy (extend ax).2 (extend ay).2
          rw [(extend ax).1, (extend ay).1] at contra
          contradiction
        simpa [dead] using le
      · have dead : hits l = 0 := by omega
        simpa [dead] using he

theorem root (ok : Valid F C B t [] n) (bc : C [] ≤ B)
    (budget : B ≤ n + C []) :
    hits t ≤ 2^(n - (B - C [])) := by
  have h := multiplicity ok
  have e : n + C [] = n - (B - C []) + B := by omega
  change hits t * 2^B ≤ 2^(n + C []) at h
  rw [e, Nat.pow_add] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))

/-- Large enough to exclude all former arms and the large side of an
    exterior cut of size at most twice the terminal depth. -/
theorem centroid (n d s q h : Nat) (hd : 1 ≤ d) (hs : 1 ≤ s) (hq : q ≤ s)
    (room : 12*d^2*s ≤ n) (arms : n ≤ h + d*(3*h+2*q)) :
    d*(q+1) ≤ 2*(d*s) ∧ 2*(d*s) < h := by
  constructor
  · have := Nat.mul_le_mul_left d (show q+1 ≤ s+s by omega)
    rw [Nat.mul_add d s s] at this
    omega
  apply Classical.byContradiction
  intro small
  have t := Nat.mul_le_mul_left d
    (show 3*h + 2*q ≤ 6*(d*s) + 2*s by omega)
  rw [Nat.mul_add d (6*(d*s)) (2*s), Nat.mul_left_comm d 6, Nat.mul_left_comm d 2] at t
  have u := Nat.mul_le_mul_right (d*s) hd
  rw [Nat.one_mul] at u
  have pos := Nat.mul_pos hd hs
  rw [Nat.pow_two, Nat.mul_assoc 12, Nat.mul_assoc d] at room
  omega

/-- U counts lost vertices, B counts surviving vertices incident to lost
    edges, m counts lost edges and c counts lost components. W also includes
    the original bridge arms attached to U. -/
theorem saving (n d s h U B m c W : Nat)
    (large : 2*(d*s) < h)
    (arms : U ≤ W) (disjoint : W + h ≤ n)
    (expansion : W ≤ d*B ∨ n-W ≤ d*B)
    (bridgeless : 2*c ≤ B) (steps : B ≤ c+s)
    (degree : 2*m ≤ 3*U+B) (connected : U+s ≤ m) :
    U ≤ d*B ∧ s ≤ (d+1)*(B-c) := by
  have cutBound := Nat.mul_le_mul_left d (show B ≤ s+s by omega)
  rw [Nat.mul_add] at cutBound
  have u : U ≤ d*B := by omega
  have b := Nat.mul_le_mul_left d (show B ≤ (B-c)+(B-c) by omega)
  rw [Nat.mul_add] at b
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Any common bound of 2^(s-r) per label and 2^s total histories force
    at least 2^r distinct labels. -/
theorem labels (s r number : Nat) (hr : r ≤ s)
    (enough : 2^s ≤ number * 2^(s-r)) : 2^r ≤ number := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(s-r) from Nat.pow_pos (by decide))
  rw [← Nat.pow_add, show r + (s-r) = s by omega]
  exact enough

end ForcedCuts
