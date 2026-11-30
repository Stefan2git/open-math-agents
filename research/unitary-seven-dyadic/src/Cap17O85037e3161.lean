import Cap17LocalOracle
import Cap17O85037e3156
import Cap17O85037e3159
import Cap17O85037e3160

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s244 : S := (131072,[13,47,127,5503,7933,8191,20023,131071],82)
theorem h244 : Closed Cap17Oracle.transition s244 := by
  apply certify 18 _ [s227,s238,s243] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h227,h238,h243⟩

def s245 : S := (524288,[13,47,127,2503,5503,7933,16381,524287],82)
theorem h245 : Closed Cap17Oracle.transition s245 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s246 : S := (16382,[31,47,2503,3301,5503,8191],55)
theorem h246 : Closed Cap17Oracle.transition s246 := by
  apply certify 18 _ [] (by decide +kernel)
  simp

def s247 : S := (55106048,[43,47,2503,3967,52813,262111,1048573,33554167],109)
theorem h247 : Closed Cap17Oracle.transition s247 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

end Cap17Nodes
