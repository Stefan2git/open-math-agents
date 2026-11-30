import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s44 : S := (2541062,[61,127,751,19423,131071,1048573,1270531,2096893],111)
theorem h44 : Closed CapacityOracle.transition s44 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s45 : S := (64600898,[127,1663,19423,131071,573763,1048447,1048573,7995391],127)
theorem h45 : Closed CapacityOracle.transition s45 := by
  apply certify 22 _ [] (by decide +kernel)
  simp

def s46 : S := (54493184,[127,19423,131071,573763,1048447,1048573,7995391,54493183],142)
theorem h46 : Closed CapacityOracle.transition s46 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s47 : S := (1048574,[61,127,1663,19423,131071,573763,1048447,1048573],110)
theorem h47 : Closed CapacityOracle.transition s47 := by
  apply certify 19 _ [s45,s46] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h45,h46⟩

end CapacityFrontier
