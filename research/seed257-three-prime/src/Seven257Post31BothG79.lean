import Seven257Restricted
import Seven257Post31BothG76
import Seven257Post31BothG77
import Seven257Post31BothG78
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s237 : S := (236982,[3,37,127,311,8191,31231],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h237 : ¬Seed257Restricted.possible {37,61} s237 := by
  apply Seed257Restricted.cut {37,61} 15 0x2aaae8000b3fa9a93a000038a3880aa0000e2a0288833888e8288383ce0e0f3838288c803fbe20002b0a8000 _ [] (by decide +kernel)
  simp

def s238 : S := (31232,[3,37,61,127,311,8191],37)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h238 : ¬Seed257Restricted.possible {37,61} s238 := by
  apply Seed257Restricted.cut {37,61} 13 0xa6ce220ca2238e20ca20a228802e000e222a88201e7bb82800aa00a2222b820282caa800a80000 _ [s230,s231,s236] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h230,h231,h236⟩

def s239 : S := (312,[3,37,61,127,311],24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h239 : ¬Seed257Restricted.possible {37,61} s239 := by
  apply Seed257Restricted.cut {37,61} 16 0x29a24e62886280a28a202ab282003a3830e288883a08002a3830aa9a880aa002a2003a600b3690a633d3f400 _ [s238,s237] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h238,h237⟩

end Seven257Post31Both
