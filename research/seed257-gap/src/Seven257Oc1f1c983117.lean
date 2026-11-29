import Seven257Oracle
import Seven257Oc1f1c983116

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s468 : S := (126944,[3,103,9343,12241,126943],48)
theorem h468 : Closed CapacityOracle.transition s468 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s469 : S := (9344,[3,103,3967,6121,9343],42)
theorem h469 : Closed CapacityOracle.transition s469 := by
  apply certify 21 _ [s467,s468] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h467,h468⟩

def s470 : S := (16248704,[3,73,16381,131071,210943,524287,12535807,16248703],119)
theorem h470 : Closed CapacityOracle.transition s470 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s471 : S := (210944,[3,73,103,6121,16381,126943,131071],71)
theorem h471 : Closed CapacityOracle.transition s471 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
