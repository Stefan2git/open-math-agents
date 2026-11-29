import Seven257Oracle
import Seven257Oc1f1c98399

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s400 : S := (507902,[103,49141,131071,149503,253951,262111,391711],107)
theorem h400 : Closed CapacityOracle.transition s400 := by
  apply certify 20 _ [s399] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h399

def s401 : S := (391712,[8191,49141,131071,149503,210943,253951,391711],113)
theorem h401 : Closed CapacityOracle.transition s401 := by
  apply certify 19 _ [] (by decide +kernel)
  simp

def s402 : S := (253952,[8191,12241,49141,131071,149503,210943,253951],108)
theorem h402 : Closed CapacityOracle.transition s402 := by
  apply certify 17 _ [s401] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h401

def s403 : S := (210944,[31,103,8191,12241,49141,131071,149503],84)
theorem h403 : Closed CapacityOracle.transition s403 := by
  apply certify 18 _ [s400] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h400

end CapacityFrontier
