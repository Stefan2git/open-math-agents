import Seven257Oracle
import Seven257Oc1f1c98310
import Seven257Oc1f1c98314

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s60 : S := (131072,[61,127,191,751,1663,8191,19423],64)
theorem h60 : Closed CapacityOracle.transition s60 := by
  apply certify 20 _ [s43] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h43

def s61 : S := (19424,[61,127,191,751,1663,8191,19423],64)
theorem h61 : Closed CapacityOracle.transition s61 := by
  apply certify 22 _ [s60,s59] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h60,h59⟩

def s62 : S := (1689608,[61,127,191,607,751,1663,16381,1048573],80)
theorem h62 : Closed CapacityOracle.transition s62 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s63 : S := (573764,[61,127,191,607,751,1663,16381,524287],79)
theorem h63 : Closed CapacityOracle.transition s63 := by
  apply certify 15 _ [s62] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h62

end CapacityFrontier
