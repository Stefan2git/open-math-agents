import Seven257Oracle
import Seven257Oc1f1c98327

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s112 : S := (1048574,[61,127,151,1663,6007,6143,8191,524287],84)
theorem h112 : Closed CapacityOracle.transition s112 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s113 : S := (16777184,[61,127,151,1663,6007,6143,524287,1048447],91)
theorem h113 : Closed CapacityOracle.transition s113 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s114 : S := (6144,[61,127,151,1663,6007,6143],52)
theorem h114 : Closed CapacityOracle.transition s114 := by
  apply certify 21 _ [s112,s111,s113] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h112,h111,h113⟩

def s115 : S := (288384,[61,127,1663,9661,131071,262111,288383],86)
theorem h115 : Closed CapacityOracle.transition s115 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

end CapacityFrontier
