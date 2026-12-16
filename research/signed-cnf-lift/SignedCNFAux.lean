namespace SignedCNF

def flipBit (b x : Bool) : Bool := if b then !x else x

def literal {V : Type} (v : V → Bool) (x : V × Bool) : Bool := v x.1 == x.2

def renameLit {V W : Type} (pi : V → W) (flip : V → Bool) (x : V × Bool) : W × Bool :=
  (pi x.1, flipBit (flip x.1) x.2)

def pullback {V W : Type} (pi : V → W) (flip : V → Bool) (v : W → Bool) : V → Bool :=
  fun x => flipBit (flip x) (v (pi x))

def clause {V : Type} (v : V → Bool) (c : List (V × Bool)) : Bool :=
  c.any (literal v)

def cnf {V : Type} (v : V → Bool) (cs : List (List (V × Bool))) : Bool :=
  cs.all (clause v)

theorem literal_rename {V W : Type} (pi : V → W) (flip : V → Bool) (v : W → Bool) (x : V × Bool) :
    literal v (renameLit pi flip x) = literal (pullback pi flip v) x := by
  rcases x with ⟨x,b⟩
  cases h1 : flip x <;> cases h2 : v (pi x) <;> cases b <;>
    simp [literal,renameLit,pullback,flipBit,h1,h2]

theorem clause_rename {V W : Type} (pi : V → W) (flip : V → Bool) (v : W → Bool) (c : List (V × Bool)) :
    clause v (c.map (renameLit pi flip)) = clause (pullback pi flip v) c := by
  induction c with
  | nil => rfl
  | cons x xs ih => simp [clause, literal_rename, show List.any (List.map (renameLit pi flip) xs) (literal v) = List.any xs (literal (pullback pi flip v)) from ih]

theorem cnf_rename {V W : Type} (pi : V → W) (flip : V → Bool) (v : W → Bool) (cs : List (List (V × Bool))) :
    cnf v (cs.map (List.map (renameLit pi flip))) = cnf (pullback pi flip v) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [cnf, clause_rename, show List.all (List.map (List.map (renameLit pi flip)) cs) (clause v) = List.all cs (clause (pullback pi flip v)) from ih]

end SignedCNF

