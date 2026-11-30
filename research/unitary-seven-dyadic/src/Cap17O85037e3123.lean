import Cap17LocalOracle
import Cap17O85037e3119
import Cap17O85037e3122

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s92 : S := (5504,[13,43,127,313,487,3061],41)
theorem h92 : Closed Cap17Oracle.transition s92 := by
  apply certify 18 _ [s77,s91] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h77,h91⟩

def s93 : S := (101294,[43,127,8191,20023,48991,50647],67)
theorem h93 : Closed Cap17Oracle.transition s93 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s94 : S := (48992,[13,43,127,487,1531,8191,20023],59)
theorem h94 : Closed Cap17Oracle.transition s94 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s95 : S := (15584,[13,43,127,487,1531,2503,8191],56)
theorem h95 : Closed Cap17Oracle.transition s95 := by
  apply certify 23 _ [s94,s93] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h94,h93⟩

end Cap17Nodes
