import Cap17LocalOracle
import Cap17O85037e3181

/-! Kernel-checked finite search subtrees. -/
namespace Cap17Nodes
open CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s328 : S := (7746218,[11,31,103,127,1213,6121,8191,131071,1048573],91)
theorem h328 : Closed Cap17Oracle.transition s328 := by
  apply certify 13 _ [s327] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h327

def s329 : S := (635961344,[11,31,127,1213,6121,131071,1048573,6749383],94)
theorem h329 : Closed Cap17Oracle.transition s329 := by
  apply certify 17 _ [] (by decide +kernel)
  simp

def s330 : S := (1048574,[11,31,103,127,1213,6121,8191,131071,524287],90)
theorem h330 : Closed Cap17Oracle.transition s330 := by
  apply certify 13 _ [s325] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h325

def s331 : S := (16777184,[11,31,103,127,1213,6121,131071,1048447,16777183],102)
theorem h331 : Closed Cap17Oracle.transition s331 := by
  apply certify 16 _ [] (by decide +kernel)
  simp

end Cap17Nodes
