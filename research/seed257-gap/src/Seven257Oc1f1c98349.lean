import Seven257Oracle
import Seven257Oc1f1c98347
import Seven257Oc1f1c98348

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s196 : S := (131072,[103,1531,6007,8191,15607,19423],67)
theorem h196 : Closed CapacityOracle.transition s196 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s197 : S := (1952,[103,607,751,1531,1951],43)
theorem h197 : Closed CapacityOracle.transition s197 := by
  apply certify 20 _ [s194,s196,s195] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h194,h196,h195⟩

def s198 : S := (16382,[61,383,607,823,6007,16381],56)
theorem h198 : Closed CapacityOracle.transition s198 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s199 : S := (824,[61,103,383,607,751],36)
theorem h199 : Closed CapacityOracle.transition s199 := by
  apply certify 23 _ [s192,s191,s197] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h192,h191,h197⟩

end CapacityFrontier
