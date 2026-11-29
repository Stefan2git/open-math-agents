import Seven257Oracle
import Seven257Oc1f1c98384
import Seven257Oc1f1c98385
import Seven257Oc1f1c98386
import Seven257Oc1f1c98387
import Seven257Oc1f1c98388
import Seven257Oc1f1c98393

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s376 : S := (95232,[3,31,73,127,191,1663,16381],48)
theorem h376 : Closed CapacityOracle.transition s376 := by
  apply certify 16 _ [s338,s343,s344,s348,s351,s353,s375] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h338,h343,h344,h348,h351,h353,h375⟩

def s377 : S := (524288,[3,191,1663,16381,74167,253951,524287],83)
theorem h377 : Closed CapacityOracle.transition s377 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s378 : S := (74168,[3,31,73,127,191,1663,16381],48)
theorem h378 : Closed CapacityOracle.transition s378 := by
  apply certify 16 _ [s376] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h376

def s379 : S := (388112,[3,73,1663,16381,63487,388111],63)
theorem h379 : Closed CapacityOracle.transition s379 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end CapacityFrontier
