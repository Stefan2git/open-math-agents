import Seven257Oracle
import Seven257Oc1f1c98384

/-! Kernel-checked finite search subtrees. -/
namespace CapacityFrontier
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s340 : S := (3405824,[3,73,1663,16381,131071,507901,776221,1048573],104)
theorem h340 : Closed CapacityOracle.transition s340 := by
  apply certify 18 _ [s339] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h339

def s341 : S := (776222,[3,73,1663,16381,131071,507901,524287,776221],103)
theorem h341 : Closed CapacityOracle.transition s341 := by
  apply certify 18 _ [s340] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h340

def s342 : S := (393144,[73,1663,131071,253951,388111,393143],85)
theorem h342 : Closed CapacityOracle.transition s342 := by
  apply certify 14 _ [] (by decide +kernel)
  simp

def s343 : S := (253952,[3,73,127,191,1663,16381,131071,253951],78)
theorem h343 : Closed CapacityOracle.transition s343 := by
  apply certify 20 _ [s341,s342] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h341,h342⟩

end CapacityFrontier
