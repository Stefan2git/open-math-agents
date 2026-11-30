import Seven257Restricted
import Seven257Post31Only37G98
import Seven257Post31Only37G102
import Seven257Post31Only37G103
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s312 : S := (253952,[103,8191,49141,97927,131071,149503,253951],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h312 : ¬Seed257Restricted.possible {37,61} s312 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e0fe9ce0038ce33a000a378dc29cc38fe03f80a2800a232c8a0438a8280e8c0a43a0a0e0a084e2690 _ [] (by decide +kernel)
  simp

def s313 : S := (149504,[31,103,8191,49141,97927,131071,149503],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h313 : ¬Seed257Restricted.possible {37,61} s313 := by
  apply Seed257Restricted.cut {37,61} 16 0xa789838a078d299e77a263028c828ca0e1a4b1a4e60a20a20800 _ [s312] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h312

def s314 : S := (97928,[31,73,103,8191,49141,97927],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h314 : ¬Seed257Restricted.possible {37,61} s314 := by
  apply Seed257Restricted.cut {37,61} 16 0x3ee0a618a6300ffa0038e2132884e0a28282821e7028880039a08a20a220a0ce323383238c8c00 _ [s295,s311,s310,s307,s309,s313] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h295,h311,h310,h307,h309,h313⟩

end Seven257Post31Only37
