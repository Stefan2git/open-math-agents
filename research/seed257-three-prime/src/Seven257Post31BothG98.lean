import Seven257Restricted
import Seven257Post31BothG86
import Seven257Post31BothG96
import Seven257Post31BothG97
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s294 : S := (196584,[37,61,823,24571,131071,196583],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h294 : ¬Seed257Restricted.possible {37,61} s294 := by
  apply Seed257Restricted.cut {37,61} 11 0x28a4a60e38c2e4e284a2802a8c38280a2028a21e0e2200 _ [] (by decide +kernel)
  simp

def s295 : S := (24572,[3,37,61,823,8191,24571],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h295 : ¬Seed257Restricted.possible {37,61} s295 := by
  apply Seed257Restricted.cut {37,61} 14 0x29a22268a8290a20ca200fe680e80e870f8829230002a2208ce0a308e210 _ [s258,s290,s293,s294] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h258,h290,h293,h294⟩

def s296 : S := (19752,[37,61,6143,8191,19751],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h296 : ¬Seed257Restricted.possible {37,61} s296 := by
  apply Seed257Restricted.cut {37,61} 11 0x398a8880e9a4f3039e2e0d0c2a1e30ca8333888880388a20c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
