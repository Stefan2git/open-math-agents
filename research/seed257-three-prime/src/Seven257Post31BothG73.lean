import Seven257Restricted
import Seven257Post31BothG72
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s219 : S := (499712,[3,127,1531,131071,246247,499711],69)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h219 : ¬Seed257Restricted.possible {37,61} s219 := by
  apply Seed257Restricted.cut {37,61} 14 0x2889ca3268c3c8a0398a0a20a028c8a0a20a0e20688a1e288a0e32a80a80a820000aa7800e888690 _ [] (by decide +kernel)
  simp

def s220 : S := (246248,[3,61,127,1531,131071,246247],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h220 : ¬Seed257Restricted.possible {37,61} s220 := by
  apply Seed257Restricted.cut {37,61} 15 0xa86a2a32a000288f829b20a29829e60e8a0e380000e68898b3038e4a40039e2789a000 _ [s218,s217,s219] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h218,h217,h219⟩

def s221 : S := (131072,[3,61,127,1531,30781,131071],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h221 : ¬Seed257Restricted.possible {37,61} s221 := by
  apply Seed257Restricted.cut {37,61} 17 0xa268e1a673387238ce1a23387280b4a24f93e4a6892800aa00a28a28a002a80000 _ [s220] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h220

end Seven257Post31Both
