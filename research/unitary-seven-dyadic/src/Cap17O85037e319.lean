import Cap17LocalOracle
import Cap17O85037e318

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s36 : S := (15608,[73,127,191,223,1951,5503,8191],61)
theorem h36 : Closed Cap17Oracle.transition s36 := by
  apply certify 15 _ [] (by decide +kernel)
  simp

def s37 : S := (260318,[73,127,191,1783,5503,8191,31231],68)
theorem h37 : Closed Cap17Oracle.transition s37 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s38 : S := (5504,[43,61,73,127,191,1783],39)
theorem h38 : Closed Cap17Oracle.transition s38 := by
  apply certify 21 _ [] (by decide +kernel)
  simp

def s39 : S := (1784,[43,61,73,127,191,223],36)
theorem h39 : Closed Cap17Oracle.transition s39 := by
  apply certify 19 _ [s36,s35] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h36,h35⟩

end Cap17Nodes
