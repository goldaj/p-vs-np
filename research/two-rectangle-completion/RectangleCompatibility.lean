namespace RectangleCompatibility

variable {I R C K : Type}

def HasRectangles (ok : R → C → Prop) (row : I → R → Prop) (col : I → C → Prop)
    (apart : I → I → Prop) (slot : I → K) : Prop :=
  ∃ (rows : K → R → Prop) (cols : K → C → Prop),
    (∀ i r, row i r → rows (slot i) r) ∧
    (∀ i c, col i c → cols (slot i) c) ∧
    (∀ k r c, rows k r → cols k c → ok r c) ∧
    (∀ i j, apart i j → slot i ≠ slot j)

theorem local_to_global_iff
    (ok : R → C → Prop) (row : I → R → Prop) (col : I → C → Prop)
    (apart : I → I → Prop) (slot : I → K) :
    HasRectangles ok row col apart slot ↔
      (∀ i j, slot i = slot j → ∀ r c, row i r → col j c → ok r c) ∧
      (∀ i j, apart i j → slot i ≠ slot j) := by
  constructor
  · intro ⟨rows, cols, a, b, good, sep⟩
    refine ⟨?_, sep⟩
    intro i j h r c hi hj
    exact good (slot j) r c (h ▸ a i r hi) (b j c hj)
  · intro ⟨cross, sep⟩
    refine ⟨fun k r => ∃ i, slot i = k ∧ row i r,
      fun k c => ∃ j, slot j = k ∧ col j c,
      ?_, ?_, ?_, sep⟩
    · intro i r h
      exact ⟨i, rfl, h⟩
    · intro j c h
      exact ⟨j, rfl, h⟩
    · intro k r c ⟨i, hi, hri⟩ ⟨j, hj, hcj⟩
      exact cross i j (hi.trans hj.symm) r c hri hcj

theorem maximal_extension (ok : R → C → Prop) (r0 : R → Prop) (c0 : C → Prop)
    (good : ∀ r c, r0 r → c0 c → ok r c) :
    ∃ (r1 : R → Prop) (c1 : C → Prop),
      (∀ r, r0 r → r1 r) ∧
      (∀ c, c0 c → c1 c) ∧
      (∀ r, r1 r ↔ ∀ c, c1 c → ok r c) ∧
      (∀ c, c1 c ↔ ∀ r, r1 r → ok r c) := by
  let r1 : R → Prop := fun r => ∀ c, c0 c → ok r c
  let c1 : C → Prop := fun c => ∀ r, r1 r → ok r c
  have hc : ∀ c, c0 c → c1 c := fun c h r hr => hr c h
  refine ⟨r1, c1, fun r h c hc0 => good r c h hc0, hc, ?_, ?_⟩
  · intro r
    constructor
    · intro hr c h
      exact h r hr
    · intro hr c h
      exact hr c (hc c h)
  · intro c
    rfl

end RectangleCompatibility
