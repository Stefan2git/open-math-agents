import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s249 : S := (131072,[61,151,3301,8191,18013,131071],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h249 : ¬Seed257Restricted.possible {37,61} s249 := by
  apply Seed257Restricted.cut {37,61} 16 0x2a5f28829398829a0a632082e60a4e0a4a0e1e64e60ce228a1a43a0288200e288922882888e02c0 _ [] (by decide +kernel)
  simp

def s250 : S := (3302,[61,151,563,3301],30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h250 : ¬Seed257Restricted.possible {37,61} s250 := by
  apply Seed257Restricted.cut {37,61} 19 0xe782928369a0a248f1a4e62338a0282881b8893e0ce632720e323380f0a21a43802888c2888880 _ [s249] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h249

def s251 : S := (2252,[13,61,127,151,2251],31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h251 : ¬Seed257Restricted.possible {37,61} s251 := by
  apply Seed257Restricted.cut {37,61} 16 0x289c8b333f0a0aa0698e2b02a802a0c38090388c8a323228803f320cce0e222833a0a02a202a2080a81280 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
