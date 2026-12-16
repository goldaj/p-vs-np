import Lean.Elab.Tactic.Omega

namespace EvenParityLies

def update {I : Type} [DecidableEq I] (w : I → Int) (p : I) (s : Int) (i : I) : Int :=
  if i = p then s else w i

theorem upperGap_preserved {I : Type} [DecidableEq I]
    (third : ∀ i j : I, ∃ k : I, k ≠ i ∧ k ≠ j)
    (w : I → Int) (p : I) (hmin : ∀ i, w p ≤ w i)
    (hgap : ∀ i, ∃ j, j ≠ i ∧ w i ≤ w j + 1)
    (step : Int) (hlo : -1 ≤ step) (hhi : step ≤ 1) :
    ∀ i, ∃ j, j ≠ i ∧ update w p (w p + step) i ≤
      update w p (w p + step) j + 1 := by
  intro i
  by_cases hip : i = p
  · subst i
    obtain ⟨j, hj, hj'⟩ := third p p
    have hh := hmin j
    refine ⟨j, hj, ?_⟩
    simp [update, hj]
    omega
  · obtain ⟨j, hji, hg⟩ := hgap i
    by_cases hjp : j = p
    · subst j
      obtain ⟨k, hki, hkp⟩ := third i p
      refine ⟨k, hki, ?_⟩
      have hh := hmin k
      simp [update, hip, hkp]
      omega
    · exact ⟨j, hji, by simpa [update, hip, hjp] using hg⟩

theorem four_certificate (a b c d l e : Int)
    (hab : a ≤ b) (hcd : c ≤ d) (gap : d ≤ c + 1)
    (count : a+b+c+d+2*l = 2*e+2) :
    e < l+b+c := by omega

end EvenParityLies
