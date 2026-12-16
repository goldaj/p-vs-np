/- Arithmetic of the (1,L,2,L) tail. Indices at most zero belong to the prefix. -/
namespace TailOffsets

def AB (L i j : Int) : Prop := j - i = 1 - L ∨ j - i = 2 ∨ j - i = 0
def AC (L i h : Int) : Prop := h - i = 1 ∨ h - i = 2 - L ∨ h - i = 0
def BC (L j h : Int) : Prop := h - j = L ∨ h - j = -L ∨ h - j = 0

def FromTail (L i j h : Int) : Prop :=
  (1 ≤ h ∧ i = h - 1 ∧ j = h - L) ∨
  (1 ≤ j ∧ i = j - 2 ∧ h = j - L) ∨
  (1 ≤ i ∧ j = i ∧ h = i)

theorem triangle {L i j h : Int} (hl : 4 ≤ L)
    (ab : AB L i j) (ac : AC L i h) (bc : BC L j h)
    (newVertex : 1 ≤ i ∨ 1 ≤ j ∨ 1 ≤ h) :
    FromTail L i j h := by
  unfold AB at ab
  unfold AC at ac
  unfold BC at bc
  unfold FromTail
  omega

-- Within a fixed triangle type, either endpoint time fixes the block.
-- The following separations distinguish the three types on each shore pair.
theorem distinct_offsets {L : Int} (hl : 4 ≤ L) :
    (1-L ≠ 2 ∧ 1-L ≠ 0 ∧ (2 : Int) ≠ 0) ∧
    ((1 : Int) ≠ 2-L ∧ (1 : Int) ≠ 0 ∧ 2-L ≠ 0) ∧
    (L ≠ -L ∧ L ≠ 0 ∧ -L ≠ 0) := by
  omega

theorem old_AB_base {L k : Int} (hl : 4 ≤ L) (hk : 1 ≤ k) :
    (k - 1 ≤ 0 ∧ k - L ≤ 0) ↔ k = 1 := by omega

theorem old_AC_base {L k : Int} (hl : 4 ≤ L) (hk : 1 ≤ k) :
    (k - 2 ≤ 0 ∧ k - L ≤ 0) ↔ k = 1 ∨ k = 2 := by omega

-- An old B0-C_h edge cannot complete a triangle with a new A.
theorem no_old_BC_join {L i h : Int} (hi : 1 ≤ i) (hh : h ≤ 0)
    (ab : AB L i 0) (ac : AC L i h) : False := by
  unfold AB at ab
  unfold AC at ac
  omega

-- An old A_i-C0 edge cannot complete a triangle with a new B.
theorem no_old_AC_join {L i j : Int} (hl : 4 ≤ L) (hi : i ≤ 0) (hj : 1 ≤ j)
    (ab : AB L i j) (bc : BC L j 0) : False := by
  unfold AB at ab
  unfold BC at bc
  omega

end TailOffsets
