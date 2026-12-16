import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/- The triple tA omits vertex A. Opposite pairs are AB,CD then AC,BD
   then AD,BC. Each field of Mass is the weight of an exact partition. -/
namespace FourMoments

structure Moments where
  ab : ℚ
  cd : ℚ
  ac : ℚ
  bd : ℚ
  ad : ℚ
  bc : ℚ
  tA : ℚ
  tB : ℚ
  tC : ℚ
  tD : ℚ

structure Mass where
  z : ℚ
  yA : ℚ
  yB : ℚ
  yC : ℚ
  yD : ℚ
  d1 : ℚ
  d2 : ℚ
  d3 : ℚ
  sAB : ℚ
  sCD : ℚ
  sAC : ℚ
  sBD : ℚ
  sAD : ℚ
  sBC : ℚ

def Mass.valid (w : Mass) : Prop :=
  0 ≤ w.z ∧ 0 ≤ w.yA ∧ 0 ≤ w.yB ∧ 0 ≤ w.yC ∧ 0 ≤ w.yD ∧
  0 ≤ w.d1 ∧ 0 ≤ w.d2 ∧ 0 ≤ w.d3 ∧
  0 ≤ w.sAB ∧ 0 ≤ w.sCD ∧ 0 ≤ w.sAC ∧ 0 ≤ w.sBD ∧ 0 ≤ w.sAD ∧ 0 ≤ w.sBC ∧
  w.z + w.yA + w.yB + w.yC + w.yD + w.d1 + w.d2 + w.d3 +
    w.sAB + w.sCD + w.sAC + w.sBD + w.sAD + w.sBC = 1

def Mass.mom (w : Mass) : Moments :=
  ⟨w.z+w.yC+w.yD+w.d1+w.sAB, w.z+w.yA+w.yB+w.d1+w.sCD,
   w.z+w.yB+w.yD+w.d2+w.sAC, w.z+w.yA+w.yC+w.d2+w.sBD,
   w.z+w.yB+w.yC+w.d3+w.sAD, w.z+w.yA+w.yD+w.d3+w.sBC,
   w.z+w.yA, w.z+w.yB, w.z+w.yC, w.z+w.yD⟩

namespace Moments
variable (m : Moments)

def T := min (min m.tA m.tB) (min m.tC m.tD)
def B := m.ab + m.cd + m.ac + m.bd + m.ad + m.bc -
  2*(m.tA + m.tB + m.tC + m.tD) - 1
def c1 := min (m.ab - m.tC - m.tD) (m.cd - m.tA - m.tB)
def c2 := min (m.ac - m.tB - m.tD) (m.bd - m.tA - m.tC)
def c3 := min (m.ad - m.tB - m.tC) (m.bc - m.tA - m.tD)

def test : Prop :=
  0 ≤ m.T ∧ -m.T ≤ m.c1 ∧ -m.T ≤ m.c2 ∧ -m.T ≤ m.c3 ∧
  0 ≤ m.B + 3*m.T ∧ m.B ≤ m.c1 + m.c2 + m.c3

end Moments

theorem necessary (w : Mass) (hw : w.valid) : w.mom.test := by
  obtain ⟨hz,ha,hb,hc,hd,h1,h2,h3,hab,hcd,hac,hbd,had,hbc,he⟩ := hw
  have ht : w.z ≤ w.mom.T := by
    unfold Moments.T
    simp only [Mass.mom, le_min_iff]
    exact ⟨⟨by linarith only [ha], by linarith only [hb]⟩,
      ⟨by linarith only [hc], by linarith only [hd]⟩⟩
  have k1 : w.d1 - w.z ≤ w.mom.c1 := by
    simp only [Moments.c1, Mass.mom, le_min_iff]
    exact ⟨by linarith only [hab], by linarith only [hcd]⟩
  have k2 : w.d2 - w.z ≤ w.mom.c2 := by
    simp only [Moments.c2, Mass.mom, le_min_iff]
    exact ⟨by linarith only [hac], by linarith only [hbd]⟩
  have k3 : w.d3 - w.z ≤ w.mom.c3 := by
    simp only [Moments.c3, Mass.mom, le_min_iff]
    exact ⟨by linarith only [had], by linarith only [hbc]⟩
  have hB : w.mom.B + 3*w.z = w.d1 + w.d2 + w.d3 := by
    simp only [Moments.B, Mass.mom]
    linarith only [he]
  exact ⟨hz.trans ht, by linarith only [h1,k1,ht], by linarith only [h2,k2,ht],
    by linarith only [h3,k3,ht], by linarith only [h1,h2,h3,hB,ht],
    by linarith only [k1,k2,k3,hB]⟩

theorem distribute (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hu : d ≤ a+b+c) :
    ∃ i j k : ℚ, 0 ≤ i ∧ i ≤ a ∧ 0 ≤ j ∧ j ≤ b ∧ 0 ≤ k ∧ k ≤ c ∧ i+j+k = d := by
  let i := min d a
  let j := min (d-i) b
  have id' : i ≤ d := min_le_left _ _
  have jd : j ≤ d-i := min_le_left _ _
  have hrem : d-i ≤ b+c := by
    rcases min_choice d a with h|h <;> change i = _ at h <;> linarith
  have hc' : d-i-j ≤ c := by
    rcases min_choice (d-i) b with h|h <;> change j = _ at h <;> linarith
  exact ⟨i,j,d-i-j, le_min hd ha, min_le_right _ _, le_min (sub_nonneg.mpr id') hb,
    min_le_right _ _, sub_nonneg.mpr jd, hc', by linarith⟩

theorem sufficient (m : Moments) (h : m.test) :
    ∃ w : Mass, w.valid ∧ w.mom = m ∧ w.z = m.T := by
  obtain ⟨hz,h1,h2,h3,hd,hu⟩ := h
  obtain ⟨i,j,k,hi,hi',hj,hj',hk,hk',hs⟩ :=
    distribute (m.c1+m.T) (m.c2+m.T) (m.c3+m.T) (m.B+3*m.T)
      (by linarith only [h1]) (by linarith only [h2]) (by linarith only [h3]) hd
      (by linarith only [hu])
  have ht : m.T ≤ min (min m.tA m.tB) (min m.tC m.tD) := le_rfl
  simp only [le_min_iff] at ht
  have ki : i-m.T ≤ m.c1 := by linarith only [hi']
  have kj : j-m.T ≤ m.c2 := by linarith only [hj']
  have kk : k-m.T ≤ m.c3 := by linarith only [hk']
  simp only [Moments.c1, Moments.c2, Moments.c3, le_min_iff] at ki kj kk
  refine ⟨⟨m.T, m.tA-m.T, m.tB-m.T, m.tC-m.T, m.tD-m.T, i, j, k,
    m.ab-m.tC-m.tD+m.T-i, m.cd-m.tA-m.tB+m.T-i,
    m.ac-m.tB-m.tD+m.T-j, m.bd-m.tA-m.tC+m.T-j,
    m.ad-m.tB-m.tC+m.T-k, m.bc-m.tA-m.tD+m.T-k⟩, ?_, ?_, rfl⟩
  · refine ⟨hz,sub_nonneg.mpr ht.1.1,sub_nonneg.mpr ht.1.2,
      sub_nonneg.mpr ht.2.1,sub_nonneg.mpr ht.2.2,hi,hj,hk,
      ?_,?_,?_,?_,?_,?_,?_⟩
    all_goals dsimp only
    · linarith only [ki.1]
    · linarith only [ki.2]
    · linarith only [kj.1]
    · linarith only [kj.2]
    · linarith only [kk.1]
    · linarith only [kk.2]
    · unfold Moments.B at hs
      linarith only [hs]
  · suffices ∀ (x y z a b : ℚ), x+(y-z)+a+(b-x-y+z-a) = b by
      have hsum : ∀ x z : ℚ, z + (x-z) = x := by intros; linarith
      simp only [Mass.mom, this, hsum]
    intros
    linarith

theorem iff_realizable (m : Moments) :
    m.test ↔ ∃ w : Mass, w.valid ∧ w.mom = m := by
  constructor
  · intro h
    obtain ⟨w, hw, he, _⟩ := sufficient m h
    exact ⟨w,hw,he⟩
  · rintro ⟨w,hw,rfl⟩
    exact necessary w hw

end FourMoments
