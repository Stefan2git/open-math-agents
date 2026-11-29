import Seven257Oracle
import Seven257Oc1f1c98319

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s80 : S := (2928,[3,13,61,127,151,751],31)
theorem h80 : Closed CapacityOracle.transition s80 := by
  apply certify 20 _ [s79,s78] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h79,h78⟩

def s81 : S := (2930402,[13,127,751,1951,9661,131071,1572511],78)
theorem h81 : Closed CapacityOracle.transition s81 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s82 : S := (131072,[13,127,751,1951,9661,49141],56)
theorem h82 : Closed CapacityOracle.transition s82 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s83 : S := (109051904,[127,1951,24571,154591,1048447,1048573,6152191,109051903],135)
theorem h83 : Closed CapacityOracle.transition s83 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
