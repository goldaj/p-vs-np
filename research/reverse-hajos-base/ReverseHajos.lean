namespace ReverseHajosCertificate

abbrev Edge := Nat × Nat

def sameEdge (p q : Edge) : Bool :=
  ((p.1 == q.1) && (p.2 == q.2)) ||
    ((p.1 == q.2) && (p.2 == q.1))

def containsEdge (es : List Edge) (e : Edge) : Bool :=
  es.any (fun f => sameEdge e f)

def validEdges (n : Nat) (es : List Edge) : Bool :=
  es.all (fun e => e.1 < n && e.2 < n && e.1 != e.2)

-- H has vertex range [0, n1+n2-1). The deleted pairs are oriented:
-- identify x1 with x2; the new bridge is y1--y2.
def reverseHajos
    (n1 n2 : Nat) (g1 g2 h : List Edge)
    (x1 y1 x2 y2 : Nat) : Bool :=
  let n := n1 + n2 - 1
  let embed2 := fun v =>
    if v == x2 then x1
    else n1 + (if v < x2 then v else v-1)
  let e1 := g1.filter (fun e => !(sameEdge e (x1,y1)))
  let e2 := (g2.filter (fun e => !(sameEdge e (x2,y2)))).map
     (fun e => (embed2 e.1, embed2 e.2))
  let expected := (y1,embed2 y2) :: (e1 ++ e2)
  validEdges n1 g1 && validEdges n2 g2 && validEdges n h &&
  containsEdge g1 (x1,y1) && containsEdge g2 (x2,y2) &&
  h.all (containsEdge expected) && expected.all (containsEdge h)

def k3 : List Edge := [(0,1),(0,2),(1,2)]
def c5 : List Edge := [(0,2),(2,1),(1,3),(3,4),(4,0)]

theorem k3_join_k3_is_c5 :
    reverseHajos 3 3 k3 k3 c5 0 1 0 1 = true := by decide

theorem opposite_edge_orientation_is_insensitive_to_edge_list_order :
    reverseHajos 3 3 [(1,0),(2,0),(2,1)] k3 c5 0 1 0 1 = true := by decide

theorem missing_bridge_is_detected :
    reverseHajos 3 3 k3 k3 [(0,2),(2,1),(3,4),(4,0)] 0 1 0 1 = false := by decide

theorem returning_deleted_edge_is_detected :
    reverseHajos 3 3 k3 k3 ((0,1)::c5) 0 1 0 1 = false := by decide

theorem nonexistent_deleted_edge_is_detected :
    reverseHajos 3 3 k3 k3 c5 0 0 0 1 = false := by decide

#print axioms k3_join_k3_is_c5
end ReverseHajosCertificate
