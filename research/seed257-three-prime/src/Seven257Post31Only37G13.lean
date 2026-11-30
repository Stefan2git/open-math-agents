import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s39 : S := (2029568,[73,1523,1663,6121,131071,524287,2029567],93)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h39 : ¬Seed257Restricted.possible {37,61} s39 := by
  apply Seed257Restricted.cut {37,61} 13 0x29fa29b860329803e0e20e2800fe02889c8e0e20388ce038ca00 _ [] (by decide +kernel)
  simp

def s40 : S := (6092,[73,991,1523,1663,3061],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h40 : ¬Seed257Restricted.possible {37,61} s40 := by
  apply Seed257Restricted.cut {37,61} 14 0xa623ca03a207c38f80e283803892b0a3280a4e2600a6388370b2a60e4a0e0e03838a20ca22080e9e00 _ [s39] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h39

def s41 : S := (3062,[73,991,1523,1531,1663],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h41 : ¬Seed257Restricted.possible {37,61} s41 := by
  apply Seed257Restricted.cut {37,61} 19 0x3e80cce32938d82890a729a0a27682802893338298cce0e20288e304e4e0e772820e222880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
