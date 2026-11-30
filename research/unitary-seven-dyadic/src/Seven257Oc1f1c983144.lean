import Seven257Oracle
import Seven257Oc1f1c983143

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s576 : S := (492488,[3,127,383,8191,61561,131071,249727],77)
theorem h576 : Closed CapacityOracle.transition s576 := by
  apply certify 16 _ [s575] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h575

def s577 : S := (249728,[3,127,383,1951,8191,61561,131071],70)
theorem h577 : Closed CapacityOracle.transition s577 := by
  apply certify 15 _ [s574,s573] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h574,h573⟩

def s578 : S := (196584,[3,127,383,1951,8191,61561,131071],70)
theorem h578 : Closed CapacityOracle.transition s578 := by
  apply certify 15 _ [s577,s576] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h577,h576⟩

def s579 : S := (131072,[3,127,383,1951,8191,61561,131071],70)
theorem h579 : Closed CapacityOracle.transition s579 := by
  apply certify 16 _ [s578] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h578

end CapacityFrontier
