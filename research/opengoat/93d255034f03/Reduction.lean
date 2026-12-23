import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod

open Finset

/- This is a conditional reduction. The premise named bound below is
   the finite upper bound checked separately by cross.cpp. The rest of
   the statement is the depth-seven case in the public task. -/
theorem CrossReduction :
  let I:=Fin 25;let J:=Fin 30;let X:=I × J;let S:=Finset I
  let M:List ℕ:=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
  let z:Fin 25→ Fin 30→ Prop:=fun i j=> (M.getD i.val 0).testBit j.val=false
  let a:Finset (Fin 25) × Finset (Fin 30):=({0,1,5,6,13,23},{2,4,7,8,12,19,23,24,28})
  let c:=fun r:S=>univ.filter fun j:J=>∀i∈r,z i j
  let f:=fun r:S=>r.product (c r)
  let w:=fun r:S=>(f r).card
  let x:X:=(11,7)
  let cl:=fun r:S=>∀i,(∀j∈c r,z i j)→ i∈r
  let b:S:={5,13,17,19}
  let A:=a.1.product a.2
  let D:=(univ.filter fun y:X=>z y.1 y.2) \ (A ∪ f b)
  let n:=fun y:X=>5 - [A,f b].countP (fun r=>decide (y∈r));
  (∀ y : X, 7 ≤ y.1.val → y.1.val ≤ 12 → z y.1 y.2 → z y.1 7 → z 11 y.2 →
     ∀ V : List S, V.length = 7 →
       (∀ u ∈ D, (¬ z u.1 y.2 ∨ ¬ z y.1 u.2) → u ∈ V.toFinset.biUnion f) →
       (V.map w).sum ≤ 292) →
  ∀y:X,((z y.1 y.2 ∧ ¬(y.1 = 0)) ∧ y.1.val ≤ 12)→ let k:=n y;
  let plan:=fun (V:List S)(t:Bool)=>
   let G:=D \ V.toFinset.biUnion f
   let H:=if t then insert x G else G;
   V.length+k=12∧(∀r∈V,cl r)∧V.Pairwise (fun r s=>w s≤ w r)∧
   571+(if t then 4 else 0)≤(V.map w).sum+54*k∧
   (t=false→∃r∈V,r.card=5∧x∈f r∧y∉f r)∧
   ∃g:X→ℕ,g x=0∧(t=true→((insert y (H.filter fun a=>g a=0)).image Prod.fst).card≤5)∧
   ∀a∈H,g a < k∧z a.1 y.2∧z y.1 a.2∧∀b∈H,g a=g b→ z a.1 b.2;
  ∀V,¬(y.1.val ≤ 6) → ¬plan V true := by
  intro I J X S M z a c f w x cl b A D n bound y hy k plan V low hp
  obtain ⟨⟨hz, _⟩, high⟩ := hy
  -- None of these rows occur in the two removed rectangles.
  have clearRows : ∀ i : Fin 25, ¬ i.val ≤ 6 → i.val ≤ 12 →
      i ∉ ({0,1,5,6,13,23} : Finset (Fin 25)) ∧
      i ∉ ({5,13,17,19} : Finset (Fin 25)) := by decide
  obtain ⟨left, right⟩ := clearRows y.1 low high
  have ha : y ∉ A := fun h => left (mem_product.mp h).1
  have hb : y ∉ f b := fun h => right (mem_product.mp h).1
  have hk : k = 5 := by simp [k, n, ha, hb]
  obtain ⟨hlen, _, _, harea, _, g, _, _, compatible⟩ := hp
  have keep : ∀ u ∈ insert x (D \ V.toFinset.biUnion f), z u.1 y.2 ∧ z y.1 u.2 := by
    intro u hu
    exact ⟨(compatible u hu).2.1, (compatible u hu).2.2.1⟩
  have hx := keep x (mem_insert_self _ _)
  -- In particular hx.2 excludes row eight since the table has a one at (8,7).
  have small : (V.map w).sum ≤ 292 := by
    apply bound y (by omega) high hz hx.2 hx.1 V (by omega)
    intro u hu bad
    by_contra missed
    have both := keep u (mem_insert_of_mem (mem_sdiff.mpr ⟨hu, missed⟩))
    exact bad.elim (fun h => h both.1) (fun h => h both.2)
  change 571 + 4 ≤ (V.map w).sum + 54*k at harea
  omega
