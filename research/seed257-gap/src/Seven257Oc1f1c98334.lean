import Seven257Oracle
import Seven257Oc1f1c98326
import Seven257Oc1f1c98327
import Seven257Oc1f1c98332
import Seven257Oc1f1c98333

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s136 : S := (6008,[3,61,127,1663,4831,6007],46)
theorem h136 : Closed CapacityOracle.transition s136 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s137 : S := (4832,[3,61,127,751,1663,4831],43)
theorem h137 : Closed CapacityOracle.transition s137 := by
  apply certify 20 _ [s132,s128,s131,s135,s136] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h132,h128,h131,h135,h136⟩

def s138 : S := (3624,[61,127,751,1663,3623],41)
theorem h138 : Closed CapacityOracle.transition s138 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s139 : S := (1664,[3,13,61,127,151,751],31)
theorem h139 : Closed CapacityOracle.transition s139 := by
  apply certify 17 _ [s108,s106,s107] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h108,h106,h107⟩

end CapacityFrontier
