import Seven257Oracle
import Seven257Oc1f1c983149
import Seven257Oc1f1c983153

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s616 : S := (499712,[3,61,1663,8191,37591,98047],59)
theorem h616 : Closed CapacityOracle.transition s616 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s617 : S := (79824,[3,61,383,1663,8191,37591],51)
theorem h617 : Closed CapacityOracle.transition s617 := by
  apply certify 16 _ [s615,s616] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h615,h616⟩

def s618 : S := (75182,[3,61,383,1663,8191,75181],52)
theorem h618 : Closed CapacityOracle.transition s618 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s619 : S := (37592,[3,37,61,127,383,1663,8191],48)
theorem h619 : Closed CapacityOracle.transition s619 := by
  apply certify 20 _ [s597,s598] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h597,h598⟩

end CapacityFrontier
