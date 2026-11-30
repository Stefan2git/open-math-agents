import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s0 : S := (15242,[127,191,1531,7621,7927,8191],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h0 : ¬Seed257Restricted.possible {37,61} s0 := by
  apply Seed257Restricted.cut {37,61} 23 0x2898e7889ca03838879e603ce4a32288878e0ca4298c0e60e2321ce0a2030e0a6283873820e230e0a21e4c _ [] (by decide +kernel)
  simp

def s1 : S := (7622,[127,191,991,1531,7621],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h1 : ¬Seed257Restricted.possible {37,61} s1 := by
  apply Seed257Restricted.cut {37,61} 19 0xe636888283ce793039e22869287888283ca24a60a63203889c0a220a2220388ccc2890ce320 _ [s0] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h0

def s2 : S := (7622,[37,103,127,191,991,3061],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h2 : ¬Seed257Restricted.possible {37,61} s2 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e6298a204e38b696298e3039e20a800a26328a03a02c80a213e0a08a20c8a22333238888c129e700 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
