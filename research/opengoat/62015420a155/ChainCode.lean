import Init

/- A local certificate for the image-set part of the placement argument.
   An edge is named by a value of E. Consecutive edges of a chain meet
   at a degree-two host vertex. Its edge occupancy has prescribed parity.
   A chain need not have distinct endpoints. -/
namespace Placement

variable {E : Type}

inductive Along (next : E → E → Prop) (s : E) : E → Prop where
  | start : Along next s s
  | step {e f : E} : Along next s e → next e f → Along next s f

def Compatible (next : E → E → Prop) (odd : E → E → Bool) (x : E → Bool) : Prop :=
  ∀ e f, next e f → (x e ^^ x f) = odd e f

theorem continueBit {a b c d : Bool}
    (h : (a ^^ b) = (c ^^ d)) (he : a = c) : b = d := by
  subst c
  cases a <;> cases b <;> cases d <;> simp_all

theorem along_chain {next : E → E → Prop} {odd : E → E → Bool}
    {x y : E → Bool} (hx : Compatible next odd x) (hy : Compatible next odd y)
    {s e : E} (walk : Along next s e) (h : x s = y s) : x e = y e := by
  induction walk with
  | start => exact h
  | @step u v _ link ih =>
    exact continueBit ((hx u v link).trans (hy u v link).symm) ih

/-- An explicit binary code that only examines the first k entries. -/
def bits (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * bits b k + if b k then 1 else 0

theorem bits_lt (b : Nat → Bool) (k : Nat) : bits b k < 2 ^ k := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    rw [bits, Nat.pow_succ]
    split <;> omega

theorem bits_eq {a b : Nat → Bool} (k : Nat) (h : bits a k = bits b k) :
    ∀ i, i < k → a i = b i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [bits] at h
    have low : bits a k = bits b k := by
      split at h <;> split at h <;> omega
    intro i hi
    by_cases same : i = k
    · subst i
      cases ha : a k <;> cases hb : b k <;> simp_all
    · exact ih low i (by omega)

/-- Every feasible image edge set is encoded injectively below 2^k.
    The k seeds and reachability are supplied by the chain decomposition. -/
theorem image_code (next : E → E → Prop) (odd : E → E → Bool)
    (seed : Nat → E) (k : Nat)
    (cover : ∀ e, ∃ i, i < k ∧ Along next (seed i) e) :
    ∃ code : (E → Bool) → Nat, (∀ x, code x < 2 ^ k) ∧
      ∀ x y, Compatible next odd x → Compatible next odd y → code x = code y → x = y := by
  refine ⟨fun x => bits (fun i => x (seed i)) k, fun _ => bits_lt _ _, ?_⟩
  intro x y hx hy h
  funext e
  obtain ⟨i, hi, walk⟩ := cover e
  exact along_chain hx hy walk (bits_eq (a := fun j => x (seed j))
    (b := fun j => y (seed j)) k h i hi)

/-- Numerical part of the first crossing argument after the local density
    estimate has been applied to the union of moved vertices. -/
theorem below_crossing (a omitted forks size : Nat)
    (deg : a ≤ forks + omitted) (sparse : 8 * forks ≤ size)
    (cover : size ≤ 4 * a + omitted) (positive : 0 < omitted) :
    a < 3 * omitted := by omega

/-- Each fork contributes three chain ends. The image code, root orders
    and continuation choices together use at most 6t + 4z bits. -/
theorem total_budget (t z k c b : Nat)
    (chains : 2 * k = 3 * t + 2 * z) (roots : c ≤ t + z) (branches : b ≤ t) :
    k + 3 * c + b ≤ 6 * t + 4 * z := by omega

/-- U is the union of q packed cycle vertices with p other omitted
    vertices. Let r count the edges from the latter into the core,
    a the edges joining them to packed cycles, and b the extra edges
    among cycle vertices. At most 2b+a third incidences are lost. -/
theorem unavailable (p q r a b interior total excess : Nat)
    (bridge : r ≤ p) (handshake : 3 * p = 2 * interior + a + r)
    (sum : total = q + b + interior + a)
    (sparse : total ≤ q + p + excess) :
    2 * b + a ≤ 2 * excess := by omega

/-- Only one endpoint of an antipodal pair needs to be unavailable to
    prevent that pair. Each bad cycle therefore uses at least half
    its vertices in the unavailable count. -/
theorem retained_length (q bad lost excess : Nat)
    (pairing : bad ≤ 2 * lost) (loss : lost ≤ 2 * excess)
    (small : 8 * excess ≤ q) :
    q ≤ 2 * (q - bad) := by omega

end Placement
