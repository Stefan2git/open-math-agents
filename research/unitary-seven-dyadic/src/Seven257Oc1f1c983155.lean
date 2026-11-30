import Seven257Oracle

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s620 : S := (262112,[37,61,127,1663,36767,131071,262111],75)
theorem h620 : Closed CapacityOracle.transition s620 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s621 : S := (36768,[37,61,127,1663,8191,36767],53)
theorem h621 : Closed CapacityOracle.transition s621 := by
  apply certify 18 _ [s620] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h620

def s622 : S := (374772,[3,37,127,383,1663,31231,262111],62)
theorem h622 : Closed CapacityOracle.transition s622 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s623 : S := (195072,[3,37,127,383,1663,8191,31231],57)
theorem h623 : Closed CapacityOracle.transition s623 := by
  apply certify 13 _ [s622] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h622

end CapacityFrontier
