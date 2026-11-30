import Seven257Oracle
import Seven257Oc1f1c98382
import Seven257Oc1f1c98384
import Seven257Oc1f1c98394

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s380 : S := (63488,[3,73,127,191,1663,16381,63487],59)
theorem h380 : Closed CapacityOracle.transition s380 := by
  apply certify 14 _ [s379] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h379

def s381 : S := (16382,[3,31,73,127,191,1663,16381],48)
theorem h381 : Closed CapacityOracle.transition s381 := by
  apply certify 18 _ [s378,s377,s380] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h378,h377,h380⟩

def s382 : S := (13578,[3,31,73,127,191,1663,8191],47)
theorem h382 : Closed CapacityOracle.transition s382 := by
  apply certify 21 _ [s331,s337,s381] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h331,h337,h381⟩

def s383 : S := (6144,[3,31,73,127,191,1663],34)
theorem h383 : Closed CapacityOracle.transition s383 := by
  apply certify 17 _ [s382] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h382

end CapacityFrontier
