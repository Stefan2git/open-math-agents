import Seven257Oracle
import Seven257Oc1f1c98389
import Seven257Oc1f1c98391

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s368 : S := (2147483648,[3,127,191,16381,131071,149503,524287,3405823,260045791,2147483647],160)
theorem h368 : Closed CapacityOracle.transition s368 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s369 : S := (229636608,[3,127,191,16381,131071,149503,524287,3405823,8126431],124)
theorem h369 : Closed CapacityOracle.transition s369 := by
  apply certify 18 _ [s368] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h368

def s370 : S := (8126432,[3,127,191,16381,131071,149503,253951,524287,3405823],119)
theorem h370 : Closed CapacityOracle.transition s370 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s371 : S := (3145722,[3,127,191,1663,16381,131071,149503,253951,524287],108)
theorem h371 : Closed CapacityOracle.transition s371 := by
  apply certify 17 _ [s356,s367,s370,s369] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h356,h367,h370,h369⟩

end CapacityFrontier
