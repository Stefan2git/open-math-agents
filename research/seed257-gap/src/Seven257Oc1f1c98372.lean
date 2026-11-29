import Seven257Oracle
import Seven257Oc1f1c98370
import Seven257Oc1f1c98371

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s288 : S := (8192,[73,127,1663,2971,3061,8191],56)
theorem h288 : Closed CapacityOracle.transition s288 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s289 : S := (744,[13,73,127,383,743],31)
theorem h289 : Closed CapacityOracle.transition s289 := by
  apply certify 25 _ [s281,s287,s288] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h281,h287,h288⟩

def s290 : S := (16382,[31,73,127,311,383,16381],45)
theorem h290 : Closed CapacityOracle.transition s290 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s291 : S := (312,[3,31,73,127,311],24)
theorem h291 : Closed CapacityOracle.transition s291 := by
  apply certify 23 _ [s290] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h290

end CapacityFrontier
