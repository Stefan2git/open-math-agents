import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s318 : S := (54001664,[73,8191,63487,131071,524287,6267367,50320351,54001663],141)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h318 : ¬Seed257Restricted.possible {37,61} s318 := by
  apply Seed257Restricted.cut {37,61} 11 0x3fcd83e60e2803ca66983a40e2d2c2ca00e92c2ca028a0a20070 _ [] (by decide +kernel)
  simp

def s319 : S := (38273024,[73,103,8191,63487,131071,524287,1572511,6267367],117)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h319 : ¬Seed257Restricted.possible {37,61} s319 := by
  apply Seed257Restricted.cut {37,61} 13 0xe828879de338288a0288b28288038a80690298ca00f8a43f0a7383a4a0a304a64e6038d2998a0a20e30a200 _ [s318] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h318

def s320 : S := (1572512,[73,103,8191,49141,63487,131071,524287,783421],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h320 : ¬Seed257Restricted.possible {37,61} s320 := by
  apply Seed257Restricted.cut {37,61} 16 0x3b38ca3380a38c1c290e6380e3329828c2880a23280a60a2328280a222881 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
