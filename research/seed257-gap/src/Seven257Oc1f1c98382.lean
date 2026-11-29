import Seven257Oracle
import Seven257Oc1f1c98378
import Seven257Oc1f1c98379
import Seven257Oc1f1c98381

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s328 : S := (7934,[3,73,191,3301,3967],35)
theorem h328 : Closed CapacityOracle.transition s328 := by
  apply certify 21 _ [s327] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h327

def s329 : S := (4584,[3,73,191,3301,3967],35)
theorem h329 : Closed CapacityOracle.transition s329 := by
  apply certify 17 _ [s328] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h328

def s330 : S := (3302,[3,13,31,73,127,191],27)
theorem h330 : Closed CapacityOracle.transition s330 := by
  apply certify 18 _ [s315,s314,s313,s312,s318] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h315,h314,h313,h312,h318⟩

def s331 : S := (79824,[31,191,8191,18541,79823],52)
theorem h331 : Closed CapacityOracle.transition s331 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end CapacityFrontier
