import Seven257Restricted
import Seven257Post31Only37G5
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s18 : S := (1572512,[73,127,1663,7927,16381,24481,131071,524287,1572511],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h18 : ¬Seed257Restricted.possible {37,61} s18 := by
  apply Seed257Restricted.cut {37,61} 15 0xe739e9e37039a6038c3a4299ca24a00298e0a2380a288039ce30e7632880e30e338c3a028a004 _ [s17] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h17

def s19 : S := (4194272,[127,1663,16381,24481,49141,524287,1157341,4194271],119)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h19 : ¬Seed257Restricted.possible {37,61} s19 := by
  apply Seed257Restricted.cut {37,61} 12 0x38cf3293838ca0e00e6938a634e70e28d3828803ccf38290ca0e3280a2800f8c38cc288c0 _ [] (by decide +kernel)
  simp

def s20 : S := (54493184,[73,127,1663,7927,16381,24481,1048573,6290047,33554167],129)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h20 : ¬Seed257Restricted.possible {37,61} s20 := by
  apply Seed257Restricted.cut {37,61} 11 0x38a6281e26d0a67cce0a20a231a4e280e72ca038a828000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
