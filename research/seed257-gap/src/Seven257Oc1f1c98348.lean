import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s192 : S := (6008,[61,103,607,751,3061],39)
theorem h192 : Closed CapacityOracle.transition s192 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s193 : S := (3135488,[103,1531,1951,6007,16381,131071,155383,1048573],105)
theorem h193 : Closed CapacityOracle.transition s193 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s194 : S := (131072,[103,1531,1951,6007,16381,19423,131071],82)
theorem h194 : Closed CapacityOracle.transition s194 := by
  apply certify 19 _ [s193] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h193

def s195 : S := (210944,[103,1531,6007,8191,15607,19423,131071],84)
theorem h195 : Closed CapacityOracle.transition s195 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

end CapacityFrontier
