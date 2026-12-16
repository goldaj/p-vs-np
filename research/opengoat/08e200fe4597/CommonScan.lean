import Init

/- A common peeling order must hit each of four explicit obstructions.
   Only the four small certificates are checked by finite computation. -/
namespace CommonScan

def ab : List (List Nat) :=
  [[0], [0,1,2,3,5], [1,2,6], [1,3,4], [2,3,4], [3,5,6], [4,5,6]]
def ac : List (List Nat) :=
  [[0,1,2,3], [0,1,4,5], [2,3,4,5], [0,2,4,6], [1,3,4,6], [1,2,5,6], [0,3,5,6]]
def bc : List (List Nat) :=
  [[0,1,2,3], [0,2,4,5], [1,3,4,5], [1,2,4,6], [0,3,4,6], [0,1,5,6], [2,3,5,6]]

-- A code adds four AB hits, each given as the decimal pair 10*i + j.
def extra : List (List Nat) :=
  [[1,4,6,62], [1,4,36,60], [1,4,36,62], [1,4,46,60], [2,4,6,61],
   [2,4,36,60], [2,4,46,60], [2,4,46,61], [4,5,36,62], [1,6,24,60],
   [1,6,46,60], [2,6,24,60], [2,6,36,60], [3,6,24,60], [4,5,46,61]]

-- Codes are numbered 1 to 15. Triple ijk is the number 100*i + 10*j + k.
def valid (d e : Nat) : Bool :=
  let i := e / 100
  let j := e / 10 % 10
  let k := e % 10
  decide (1 ≤ d ∧ d ≤ 15 ∧ i < 7 ∧ j < 7 ∧ k < 7 ∧
    j ∉ ab.getD i [] ∧ 10*i+j ∉ extra.getD (d-1) [] ∧
    k ∉ ac.getD i [] ∧ k ∉ bc.getD j [])

def ends (e : Nat) : List Nat := [e / 100, 7 + e / 10 % 10, 14 + e % 10]

def Blocked (S : Nat → Prop) (x : Nat) : Prop :=
  ∃ d e f, e ≠ f ∧ valid d e = true ∧ valid d f = true ∧
    x ∈ ends e ∧ x ∈ ends f ∧ ∀ y ∈ ends e ++ ends f, S y

inductive Scan : (Nat → Prop) → Prop
  | done {S} (empty : ∀ x, ¬ S x) : Scan S
  | step {S} (x : Nat) (present : S x) (legal : ¬ Blocked S x)
      (rest : Scan (fun y => S y ∧ y ≠ x)) : Scan S

abbrev Row := Nat × Nat × Nat × Nat
def nodes (W : List Row) := W.map Prod.fst

abbrev Correct (W : List Row) (row : Row) : Prop :=
  let (x,d,e,f) := row
  x < 21 ∧ e ≠ f ∧ valid d e = true ∧ valid d f = true ∧
    x ∈ ends e ∧ x ∈ ends f ∧ ∀ y ∈ ends e ++ ends f, y ∈ nodes W

-- First scanned vertex of the surviving witness set would have two edges.
theorem avoids (W : List Row) (ne : nodes W ≠ [])
    (ok : ∀ row ∈ W, Correct W row) {S : Nat → Prop}
    (scan : Scan S) : (∀ y ∈ nodes W, S y) → False := by
  induction scan with
  | done empty =>
    intro h
    cases hw : nodes W with
    | nil => exact ne hw
    | cons x xs => exact empty x (h x (by rw [hw]; simp))
  | step x _ legal _ ih =>
    intro h
    have out : x ∉ nodes W := by
      intro hx
      obtain ⟨⟨z,d,e,f⟩, hr, hz⟩ := List.mem_map.mp hx
      change z = x at hz
      subst z
      obtain ⟨_, neq, he, hf, ie, jf, inside⟩ := ok _ hr
      exact legal ⟨d,e,f,neq,he,hf,ie,jf,fun y hy => h y (inside y hy)⟩
    exact ih fun y hy => ⟨h y hy, fun eq => out (eq ▸ hy)⟩

theorem hit (W : List Row) (ne : nodes W ≠ [])
    (ok : ∀ row ∈ W, Correct W row) {S : Nat → Prop} {h : Nat}
    (remain : ∀ x, x < 21 → x ≠ h → S x) (scan : Scan S) : h ∈ nodes W := by
  apply Decidable.byContradiction
  intro absent
  apply avoids W ne ok scan
  intro x hx
  obtain ⟨⟨z,d,e,f⟩, hr, hz⟩ := List.mem_map.mp hx
  change z = x at hz
  subst z
  exact remain x (ok _ hr).1 (fun eq => absent (eq ▸ hx))

-- Each row gives the vertex, one code, and two triples in that code.
def w1 : List Row :=
  [(3,10,353,361), (4,10,452,460), (5,10,513,520), (6,10,611,622),
   (8,10,513,611), (9,10,520,622), (12,10,353,452), (13,10,361,460),
   (14,10,460,520), (15,10,361,611), (16,10,452,622), (17,10,353,513)]
def w2 : List Row :=
  [(0,13,35,45), (2,1,230,241), (3,1,305,361), (4,1,405,460),
   (7,1,305,405), (10,1,35,230), (11,13,45,241), (13,1,361,460),
   (14,1,230,460), (15,1,241,361), (19,1,35,305)]
def w3 : List Row :=
  [(0,2,26,35), (2,2,206,230), (4,2,405,460), (5,2,504,520),
   (7,2,206,405), (9,2,26,520), (10,2,35,230), (13,2,64,460),
   (14,2,230,460), (18,2,64,504), (19,2,35,405), (20,2,26,206)]
def w4 : List Row :=
  [(0,13,16,45), (2,13,206,241), (3,13,305,353), (5,13,504,513),
   (6,1,604,611), (7,13,206,305), (8,13,16,513), (11,13,45,241),
   (12,13,54,353), (15,13,241,611), (17,13,353,513), (18,13,54,504),
   (19,13,45,305), (20,13,16,206)]

-- S may omit at most one of the 21 vertices, h. Taking h = 21 covers no deletion.
theorem noScan {S : Nat → Prop} (h : Nat)
    (remain : ∀ x, x < 21 → x ≠ h → S x) : ¬ Scan S := by
  intro scan
  have a := hit w1 (by decide) (by decide) remain scan
  have b := hit w2 (by decide) (by decide) remain scan
  have c := hit w3 (by decide) (by decide) remain scan
  have d := hit w4 (by decide) (by decide) remain scan
  have empty : ∀ x ∈ nodes w1, x ∈ nodes w2 → x ∈ nodes w3 → x ∉ nodes w4 := by
    decide
  exact empty h a b c d

end CommonScan
