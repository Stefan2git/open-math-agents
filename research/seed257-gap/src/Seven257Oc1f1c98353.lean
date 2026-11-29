import Seven257Oracle
import Seven257Oc1f1c98343
import Seven257Oc1f1c98349
import Seven257Oc1f1c98350
import Seven257Oc1f1c98351
import Seven257Oc1f1c98352

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s212 : S := (8192,[47,103,487,607,1531,8191],50)
theorem h212 : Closed CapacityOracle.transition s212 := by
  apply certify 20 _ [s209,s208,s211] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h209,h208,h211⟩

def s213 : S := (488,[19,47,103,383,487],30)
theorem h213 : Closed CapacityOracle.transition s213 := by
  apply certify 22 _ [s206,s212] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h206,h212⟩

def s214 : S := (282,[3,19,47,61,103],20)
theorem h214 : Closed CapacityOracle.transition s214 := by
  apply certify 25 _ [s173,s201,s200,s199,s198,s213] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h173,h201,h200,h199,h198,h213⟩

def s215 : S := (210944,[61,103,6007,8191,29023,131071],66)
theorem h215 : Closed CapacityOracle.transition s215 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
