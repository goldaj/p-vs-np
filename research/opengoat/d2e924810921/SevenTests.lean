import Mathlib.Tactic.Ring

/- Three affine scorers on the augmented pair (1,x),(1,y). The empty
   test will only be needed for the transitive triangle with a double. -/
namespace SevenTests

structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ

def dot (p a : Triple) := p.x*a.x + p.y*a.y + p.z*a.z

def det (a b c : Triple) :=
  a.x*(b.y*c.z-b.z*c.y) + a.y*(b.z*c.x-b.x*c.z) + a.z*(b.x*c.y-b.y*c.x)

def eval (p q r a : Triple) : Triple := ⟨dot p a, dot q a, dot r a⟩

theorem volume (p q r a b c : Triple) :
    det (eval p q r a) (eval p q r b) (eval p q r c) = det p q r * det a b c := by
  simp only [det, eval, dot]
  ring

structure Point where
  x : ℤ
  y : ℤ

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def score (f : Form) (p : Point) := f.a + f.b*p.x + f.c*p.y + f.d*p.x*p.y

def diff (o p : Point) : Triple := ⟨p.x-o.x, p.y-o.y, (p.x-o.x)*(p.y-o.y)⟩
def coeff (o : Point) (f : Form) : Triple := ⟨f.b+f.d*o.y, f.c+f.d*o.x, f.d⟩

theorem linear (f : Form) (o a : Point) :
    dot (coeff o f) (diff o a) = score f a - score f o := by
  simp only [coeff, dot, diff, score]
  ring

def off (p q r : Form) (z : Point) :=
  score p z = 0 ∧ score q z = 0 ∧ score r z = 0

def green (p q r : Form) (z : Point) :=
  score p z = 0 ∧ score q z ≠ 0 ∧ score r z = 0

def live (p q r : Form) (a b c : Point) :=
  (score p a ≠ 0 ∧ score q a = 0 ∧ score r a = 0) ∧
  green p q r b ∧ (score p c = 0 ∧ score q c = 0 ∧ score r c ≠ 0)

variable {p q r : Form} {a b c o z : Point}

theorem independent (h : live p q r a b c) (d : off p q r o) :
    det (coeff o p) (coeff o q) (coeff o r) ≠ 0 ∧
    det (diff o a) (diff o b) (diff o c) ≠ 0 := by
  have eq := volume (coeff o p) (coeff o q) (coeff o r) (diff o a) (diff o b) (diff o c)
  have diag : det (coeff o p) (coeff o q) (coeff o r) * det (diff o a) (diff o b) (diff o c) =
      score p a * (score q b * score r c) := by
    rw [← eq]
    simp [det, eval, linear, d.1, d.2.1, d.2.2, h.1.2.1, h.1.2.2, h.2.1.1,
      h.2.1.2.2, h.2.2.1, h.2.2.2.1]
  have ok := mul_ne_zero h.1.1 (mul_ne_zero h.2.1.2.1 h.2.2.2.2)
  rw [← diag] at ok
  exact ⟨left_ne_zero_of_mul ok, right_ne_zero_of_mul ok⟩

/-- Any two points rejected by all three forms have the same coordinates. -/
theorem common (h : live p q r a b c) (d : off p q r o) (dz : off p q r z) :
    z.x = o.x ∧ z.y = o.y := by
  have inv := (independent h d).1
  have zero (u v : Triple) : det (diff o z) u v = 0 := by
    apply (mul_eq_zero.mp (show det (coeff o p) (coeff o q) (coeff o r) *
        det (diff o z) u v = 0 from ?_)).resolve_left inv
    rw [← volume]
    have eq : eval (coeff o p) (coeff o q) (coeff o r) (diff o z) = ⟨0,0,0⟩ := by
      simp [eval, linear, d.1, d.2.1, d.2.2, dz.1, dz.2.1, dz.2.2]
    rw [eq]
    simp [det]
  constructor
  · have hx := zero ⟨0,1,0⟩ ⟨0,0,1⟩
    simpa [det, diff, sub_eq_zero] using hx
  · have hy := zero ⟨0,0,1⟩ ⟨1,0,0⟩
    simpa [det, diff, sub_eq_zero] using hy

structure Slopes where
  l : ℤ
  r : ℤ

/-- Each live singleton records the two intercepts. For the word AB
    use the left slope of B and the right slope of A. -/
def pair (a b : Point) (A B : Slopes) : Point :=
  ⟨B.l*a.x+b.x, A.r*b.y+a.y⟩

variable {A B C : Slopes}

theorem head {m x y k u : ℤ}
    (l : m*x+k = u) (r : m*y+k = u) : k = u ∨ x = y := by
  have f : m*(x-y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact add_right_cancel (l.trans r.symm)
  rcases mul_eq_zero.mp f with f|f
  · left
    simpa [f] using l
  exact Or.inr (sub_eq_zero.mp f)

/-- Four mixed words AB, AC, BA, CA. -/
theorem star (h : live p q r a b c)
    (ab : off p q r (pair a b A B)) (ac : off p q r (pair a c A C))
    (ba : off p q r (pair b a B A)) (ca : off p q r (pair c a C A)) : False := by
  let t := pair a b A B
  have hx : a.x = t.x ∨ b.x = c.x :=
    head (m:=A.l) (common h ab ba).1 (common h ab ca).1
  have hy : a.y = t.y ∨ b.y = c.y :=
    head (m:=A.r) (common h ab ab).2 (common h ab ac).2
  have d : det (diff t a) (diff t b) (diff t c) ≠ 0 := (independent h ab).2
  apply d
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    simp only [det, diff, hx, hy] <;> ring

/-- Four mixed words AB, AC, BA, BC. Exchanging the readers
    and reversing the inputs covers the two-head version. -/
theorem tails (h : live p q r a b c)
    (ab : off p q r (pair a b A B)) (ac : off p q r (pair a c A C))
    (ba : off p q r (pair b a B A)) (bc : off p q r (pair b c B C)) : False := by
  let t := pair a b A B
  have h₁ : a.y = t.y ∨ b.y = c.y :=
    head (m:=A.r) (common h ab ab).2 (common h ab ac).2
  have h₂ : b.y = t.y ∨ a.y = c.y :=
    head (m:=B.r) (common h ab ba).2 (common h ab bc).2
  have d : det (diff t a) (diff t b) (diff t c) ≠ 0 := (independent h ab).2
  apply d
  rcases h₁ with ha|ha <;> rcases h₂ with hb|hb
  · simp only [det, diff, ha, hb]; ring
  · have hc := hb.symm.trans ha
    simp only [det, diff, ha, hc]; ring
  · have hc := ha.symm.trans hb
    simp only [det, diff, hb, hc]; ring
  · simp only [det, diff, ha, hb]; ring

/-- A second green point can move only on a horizontal or vertical line
    through the common rejection. Off both lines there is no freedom. -/
theorem same_green (h : live p q r a b c) (d : off p q r o) (g : green p q r z)
    (hx : b.x ≠ o.x) (hy : b.y ≠ o.y) : z.x = b.x ∧ z.y = b.y := by
  have inv := (independent h d).1
  have zero (u : Triple) : det (diff o b) (diff o z) u = 0 := by
    have e := volume (coeff o p) (coeff o q) (coeff o r) (diff o b) (diff o z) u
    apply (mul_eq_zero.mp (show det (coeff o p) (coeff o q) (coeff o r) *
        det (diff o b) (diff o z) u = 0 from ?_)).resolve_left inv
    rw [← e]
    simp [det, eval, linear, d.1, d.2.1, d.2.2, h.2.1.1, h.2.1.2.2, g.1, g.2.2]
  have nx := sub_ne_zero.mpr hx
  have ny := sub_ne_zero.mpr hy
  have xy : (b.x-o.x)*(z.y-o.y) = (b.y-o.y)*(z.x-o.x) := by
    apply sub_eq_zero.mp
    calc
      _ = det (diff o b) (diff o z) ⟨0,0,1⟩ := by simp only [det,diff]; ring
      _ = 0 := zero _
  have zx : z.x - o.x ≠ 0 := by
    intro e
    rw [e, mul_zero] at xy
    have ey := sub_eq_zero.mp ((mul_eq_zero.mp xy).resolve_left nx)
    have ex := sub_eq_zero.mp e
    apply g.2.1
    simpa only [score, ex, ey] using (show score q o = 0 from d.2.1)
  have zy : z.y - o.y ≠ 0 := by
    intro e
    rw [e, mul_zero] at xy
    exact mul_ne_zero ny zx xy.symm
  have fx : (b.y-o.y)*(z.y-o.y)*(z.x-b.x) = 0 := by
    calc
      _ = det (diff o b) (diff o z) ⟨1,0,0⟩ := by simp only [det,diff]; ring
      _ = 0 := zero _
  have fy : (b.x-o.x)*(z.x-o.x)*(b.y-z.y) = 0 := by
    calc
      _ = det (diff o b) (diff o z) ⟨0,1,0⟩ := by simp only [det,diff]; ring
      _ = 0 := zero _
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp fx).resolve_left (mul_ne_zero ny zy)),
    (sub_eq_zero.mp ((mul_eq_zero.mp fy).resolve_left (mul_ne_zero nx zx))).symm⟩

/-- Transitive mixed pairs AB, AC, BC. Add BB and require the first
    score to be nonzero at the empty word. -/
theorem triangle (h : live p q r a b c)
    (ab : off p q r (pair a b A B)) (ac : off p q r (pair a c A C))
    (bc : off p q r (pair b c B C)) (bb : green p q r (pair b b B B))
    (empty : score p ⟨0,0⟩ ≠ 0) : False := by
  let t := pair a b A B
  have d : det (diff t a) (diff t b) (diff t c) ≠ 0 := (independent h ab).2
  have h₁ : a.y = t.y ∨ b.y = c.y :=
    head (m:=A.r) (common h ab ab).2 (common h ab ac).2
  have h₂ : c.x = t.x ∨ a.x = b.x :=
    head (m:=C.l) (common h ab ac).1 (common h ab bc).1
  have hx : b.x ≠ t.x := by
    intro hb
    apply d
    rcases h₂ with hc|ha
    · simp only [det,diff,hb,hc]; ring
    · simp only [det,diff,ha,hb]; ring
  have hy : b.y ≠ t.y := by
    intro hb
    apply d
    rcases h₁ with ha|hc
    · simp only [det,diff,ha,hb]; ring
    · have hcy := hc.symm.trans hb
      simp only [det,diff,hcy,hb]; ring
  have same := same_green h ab bb hx hy
  have left : B.l ≠ 0 := by
    intro f
    apply hx
    simp [t,pair,f]
  have right : B.r ≠ 0 := by
    intro f
    apply hy
    have ht : B.r*c.y+b.y = t.y := (common h ab bc).2
    simpa [f] using ht
  have xx : B.l*b.x+b.x = b.x := same.1
  have yy : B.r*b.y+b.y = b.y := same.2
  have bx : b.x = 0 := (mul_eq_zero.mp (add_right_cancel
    (xx.trans (zero_add b.x).symm))).resolve_left left
  have by' : b.y = 0 := (mul_eq_zero.mp (add_right_cancel
    (yy.trans (zero_add b.y).symm))).resolve_left right
  apply empty
  simpa only [score, bx, by'] using h.2.1.1

end SevenTests
