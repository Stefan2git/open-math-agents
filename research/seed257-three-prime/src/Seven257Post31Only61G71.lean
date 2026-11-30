import Seven257Restricted
import Seven257Post31Only61G70
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s213 : S := (131072,[3,127,1663,8191,9661,91621,131071],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h213 : ¬Seed257Restricted.possible {37,61} s213 := by
  apply Seed257Restricted.cut {37,61} 17 0xa83e30a7282a2680e2893b068a4e08ce2884a28038ce30038e003e0e08e3a630f0338a0e30c00 _ [s212] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h212

def s214 : S := (91622,[3,127,1663,8191,9661,91621],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h214 : ¬Seed257Restricted.possible {37,61} s214 := by
  apply Seed257Restricted.cut {37,61} 16 0xa39d838a4a238820388a98383838834f328278f28a83c0a2800e2ccf300a82c0a38a202e028a00a82c38400 _ [s213] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h213

def s215 : S := (131072,[61,127,751,8191,9661,79823,131071],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h215 : ¬Seed257Restricted.possible {37,61} s215 := by
  apply Seed257Restricted.cut {37,61} 20 0x39e84fa0a67ca03c7e7803b80b34393888287234a4f02f04a2370 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
