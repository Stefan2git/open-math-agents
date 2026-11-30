import Seven257Restricted
import Seven257Post31Only37G87
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s264 : S := (97452032,[13,73,127,191,8191,131071,1048573,97452031],97)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h264 : ¬Seed257Restricted.possible {37,61} s264 := by
  apply Seed257Restricted.cut {37,61} 11 0x29a8a00a28ce32c03a0b8380f328cc0e738283e0a038ca28c0ec0a3b02a0010 _ [] (by decide +kernel)
  simp

def s265 : S := (97452032,[13,73,127,191,131071,524287,1048447,97452031],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h265 : ¬Seed257Restricted.possible {37,61} s265 := by
  apply Seed257Restricted.cut {37,61} 11 0x3ce80b3699e703a738c0bc039fe280b8f000a82a00a832cb80a82c2cb800b38a80000 _ [] (by decide +kernel)
  simp

def s266 : S := (1048448,[13,73,127,191,1487,8191,131071,524287],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h266 : ¬Seed257Restricted.possible {37,61} s266 := by
  apply Seed257Restricted.cut {37,61} 13 0x39e72a1288980fca4a72928028a0e30e2628288288e30000e8a64389a70b0b210 _ [s263,s264] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h263,h264⟩

end Seven257Post31Only37
