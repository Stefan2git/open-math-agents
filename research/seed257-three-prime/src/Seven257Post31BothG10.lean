import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s30 : S := (49929288,[3,13,127,487,887,16381,1048573,4194271],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h30 : ¬Seed257Restricted.possible {37,61} s30 := by
  apply Seed257Restricted.cut {37,61} 12 0x3b0fa438a00a328ca0388a1c8e82800a69a0298c38dda628a0e202a0a43e806e84028a2b0a2aa00000 _ [] (by decide +kernel)
  simp

def s31 : S := (8522758418,[3,13,127,487,887,16381,1048573,33554167],86)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h31 : ¬Seed257Restricted.possible {37,61} s31 := by
  apply Seed257Restricted.cut {37,61} 17 0x3fae26a10e73e8a12c02e8380aa87803e800ea1e227a800028a70aaa8000e89a842aaaa00000000 _ [] (by decide +kernel)
  simp

def s32 : S := (33548288,[3,13,127,487,887,16381,1048573,4194271],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h32 : ¬Seed257Restricted.possible {37,61} s32 := by
  apply Seed257Restricted.cut {37,61} 16 0x2a6b0a02b0e2e28a8002aac00043ca332886db2a4a79c28a003e088a68cc3330a4000 _ [s30,s31] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h30,h31⟩

end Seven257Post31Both
