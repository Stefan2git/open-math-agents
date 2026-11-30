import Cap17LocalOracle

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s216 : S := (15608,[79,127,257,823,8191,15607],54)
theorem h216 : Closed Cap17Oracle.transition s216 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s217 : S := (632,[61,79,103,127,257],30)
theorem h217 : Closed Cap17Oracle.transition s217 := by
  apply certify 19 _ [s216] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h216

def s218 : S := (15608,[43,79,103,127,191,15607],43)
theorem h218 : Closed Cap17Oracle.transition s218 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s219 : S := (1952,[43,79,103,127,191,1951],40)
theorem h219 : Closed Cap17Oracle.transition s219 := by
  apply certify 15 _ [s218] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h218

end Cap17Nodes
