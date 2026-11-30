import Seven257Oracle
import Seven257Oc1f1c983150
import Seven257Oc1f1c983151
import Seven257Oc1f1c983152

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s612 : S := (1048574,[3,61,383,1663,37591,131071,262111,1048573],93)
theorem h612 : Closed CapacityOracle.transition s612 := by
  apply certify 14 _ [s609,s610,s611] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h609,h610,h611⟩

def s613 : S := (524222,[3,61,383,1663,37591,131071,524221],74)
theorem h613 : Closed CapacityOracle.transition s613 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s614 : S := (374784,[3,61,383,1663,37591,131071,262111],73)
theorem h614 : Closed CapacityOracle.transition s614 := by
  apply certify 22 _ [s607,s612,s613] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h607,h612,h613⟩

def s615 : S := (196584,[3,61,383,1663,8191,37591,131071],68)
theorem h615 : Closed CapacityOracle.transition s615 := by
  apply certify 22 _ [s602,s600,s601,s603,s614] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h602,h600,h601,h603,h614⟩

end CapacityFrontier
