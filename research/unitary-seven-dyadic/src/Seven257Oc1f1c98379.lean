import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s316 : S := (63464,[13,73,127,4583,16381,63463],55)
theorem h316 : Closed CapacityOracle.transition s316 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s317 : S := (16382,[13,73,127,4583,7933,8191],51)
theorem h317 : Closed CapacityOracle.transition s317 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s318 : S := (4584,[13,73,127,3967,4583],37)
theorem h318 : Closed CapacityOracle.transition s318 := by
  apply certify 20 _ [s317,s316] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h317,h316⟩

def s319 : S := (1048448,[31,191,9343,26407,49141,131071,524287,1048447],108)
theorem h319 : Closed CapacityOracle.transition s319 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end CapacityFrontier
