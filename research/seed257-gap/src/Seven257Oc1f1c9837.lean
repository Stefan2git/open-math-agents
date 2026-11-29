import Seven257Oracle
import Seven257Oc1f1c9834
import Seven257Oc1f1c9836

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s28 : S := (6008,[13,127,487,607,751,3061],46)
theorem h28 : Closed CapacityOracle.transition s28 := by
  apply certify 20 _ [s26,s25,s24] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h26,h25,h24⟩

def s29 : S := (3062,[13,127,487,607,751,1531],45)
theorem h29 : Closed CapacityOracle.transition s29 := by
  apply certify 20 _ [s19] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h19

def s30 : S := (1214,[13,127,383,487,607,751],43)
theorem h30 : Closed CapacityOracle.transition s30 := by
  apply certify 23 _ [s29,s28,s27] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h29,h28,h27⟩

def s31 : S := (752,[13,127,383,487,607,751],43)
theorem h31 : Closed CapacityOracle.transition s31 := by
  apply certify 21 _ [s30] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h30

end CapacityFrontier
