import Cap17LocalOracle
import Cap17O85037e3110

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s44 : S := (13724,[127,1783,5503,7933,8191,13723],66)
theorem h44 : Closed Cap17Oracle.transition s44 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s45 : S := (7934,[47,73,127,1783,5503,7933],51)
theorem h45 : Closed Cap17Oracle.transition s45 := by
  apply certify 22 _ [s43,s44] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h43,h44⟩

def s46 : S := (149504,[43,47,127,223,7927,16381,131071,149503],83)
theorem h46 : Closed Cap17Oracle.transition s46 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

def s47 : S := (16382,[43,47,73,127,223,7927,8191],54)
theorem h47 : Closed Cap17Oracle.transition s47 := by
  apply certify 24 _ [] (by decide +kernel)
  simp

end Cap17Nodes
