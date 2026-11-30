import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s408 : S := (391712,[3,3967,9343,12241,131071,210943],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h408 : ¬Seed257Restricted.possible {37,61} s408 := by
  apply Seed257Restricted.cut {37,61} 14 0x28a4b3930e34e24c8a698392980f82a4e30e2303e8e3029330e7e64e03a03cc0e632cce000e8a00 _ [] (by decide +kernel)
  simp

def s409 : S := (146892,[3,103,3967,9343,12241,131071],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h409 : ¬Seed257Restricted.possible {37,61} s409 := by
  apply Seed257Restricted.cut {37,61} 14 0xf89dc2929a0a620398cb288298e000e728387282998ce0a0a0e3028a2028c2c80 _ [s408] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h408

def s410 : S := (131072,[3,103,9343,12241,126943],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h410 : ¬Seed257Restricted.possible {37,61} s410 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a08b9282c8ca2260cc298a00a60a983e28029e0f9882a70a3800a8038a630b0a20a200 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
