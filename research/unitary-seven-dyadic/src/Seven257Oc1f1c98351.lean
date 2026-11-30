import Seven257Oracle
import Seven257Oc1f1c98350

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s204 : S := (210944,[19,103,751,3061,8191,15583,131071],72)
theorem h204 : Closed CapacityOracle.transition s204 := by
  apply certify 19 _ [s203] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h203

def s205 : S := (15584,[19,103,487,751,3061,8191],50)
theorem h205 : Closed CapacityOracle.transition s205 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s206 : S := (752,[19,103,383,487,751],34)
theorem h206 : Closed CapacityOracle.transition s206 := by
  apply certify 20 _ [s205,s204] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h205,h204⟩

def s207 : S := (131072,[47,103,487,8191,19423,48991,131071],77)
theorem h207 : Closed CapacityOracle.transition s207 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end CapacityFrontier
