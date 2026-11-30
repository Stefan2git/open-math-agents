import Seven257Restricted
import Seven257Post31BothG2
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s240 : S := (128,[3,3,13,37,61],14)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h240 : ¬Seed257Restricted.possible {37,61} s240 := by
  apply Seed257Restricted.cut {37,61} 20 0xe3e0b289828c693e0388c0ca24a1a228243c7cd298a200a8a0a282a8000 _ [s6] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h6

def s241 : S := (499712,[61,887,8191,13183,49141],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h241 : ¬Seed257Restricted.possible {37,61} s241 := by
  apply Seed257Restricted.cut {37,61} 14 0x398a0a21ce0e796c28a8302cd0e689380e9882ee8280a00aa20ca2002b8280a80b8202a18c0a220 _ [] (by decide +kernel)
  simp

def s242 : S := (24572,[61,887,8191,13183,24571],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h242 : ¬Seed257Restricted.possible {37,61} s242 := by
  apply Seed257Restricted.cut {37,61} 12 0xe9882b83288138a20a0a1e24b3288a0800b2a1a4ee206b0a4a02803e30a20a2330a0e222882038c890 _ [s241] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h241

end Seven257Post31Both
