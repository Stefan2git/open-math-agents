import Cap17LocalOracle
import Cap17O85037e3129

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s120 : S := (2096894,[13,2503,5503,131071,388111,499711,524287,1048447],117)
theorem h120 : Closed Cap17Oracle.transition s120 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s121 : S := (1048448,[13,2503,5503,131071,388111,499711,524287,1048447],117)
theorem h121 : Closed Cap17Oracle.transition s121 := by
  apply certify 16 _ [s120,s119] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h120,h119⟩

def s122 : S := (851864,[2503,5503,131071,388111,499711,524287,851863],113)
theorem h122 : Closed Cap17Oracle.transition s122 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s123 : S := (524288,[13,2503,5503,8191,131071,388111,499711,524287],110)
theorem h123 : Closed Cap17Oracle.transition s123 := by
  apply certify 19 _ [s118,s121,s122] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h118,h121,h122⟩

end Cap17Nodes
