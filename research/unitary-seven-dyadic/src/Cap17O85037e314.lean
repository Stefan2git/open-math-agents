import Cap17LocalOracle
import Cap17O85037e313

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s16 : S := (74168,[73,127,223,487,5503,6121,8191],64)
theorem h16 : Closed Cap17Oracle.transition s16 := by
  apply certify 20 _ [s14,s13,s15] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h14,h13,h15⟩

def s17 : S := (6122,[73,127,223,487,5503,6121],51)
theorem h17 : Closed Cap17Oracle.transition s17 := by
  apply certify 19 _ [s16] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h16

def s18 : S := (18542,[43,73,127,487,1531,1783,16381],59)
theorem h18 : Closed Cap17Oracle.transition s18 := by
  apply certify 20 _ [] (by decide +kernel)
  simp

def s19 : S := (262112,[43,1531,1783,8191,15583,18541,131071],81)
theorem h19 : Closed Cap17Oracle.transition s19 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

end Cap17Nodes
