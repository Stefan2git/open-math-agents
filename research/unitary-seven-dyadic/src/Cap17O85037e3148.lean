import Cap17LocalOracle
import Cap17O85037e3147

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s192 : S := (2096894,[61,631,13183,97927,131071,524287,1397761,2096893],119)
theorem h192 : Closed Cap17Oracle.transition s192 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s193 : S := (1048574,[61,127,631,5503,13183,97927,131071,1048447,1048573],118)
theorem h193 : Closed Cap17Oracle.transition s193 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s194 : S := (13184,[61,127,631,5503,8191,12241,13183],71)
theorem h194 : Closed Cap17Oracle.transition s194 := by
  apply certify 22 _ [s191,s192,s193] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h191,h192,h193⟩

def s195 : S := (12242,[61,103,127,631,5503,6121,8191],63)
theorem h195 : Closed Cap17Oracle.transition s195 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

end Cap17Nodes
