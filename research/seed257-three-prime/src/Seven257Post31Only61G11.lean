import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s33 : S := (1048574,[13,127,487,607,751,12241,1048447,1048573],88)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h33 : ¬Seed257Restricted.possible {37,61} s33 := by
  apply Seed257Restricted.cut {37,61} 14 0x28a63e62038a0e0288ca022a24a69c028da78d32b80a378a1c0a84c2f038a82a0000 _ [] (by decide +kernel)
  simp

def s34 : S := (810368,[13,127,487,607,751,8191,12241,524287],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h34 : ¬Seed257Restricted.possible {37,61} s34 := by
  apply Seed257Restricted.cut {37,61} 18 0xb8a0a029a029a9a7888dce082b003f00a63a3280a8c003fc0aa2800a82a000 _ [s33] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h33

def s35 : S := (391712,[13,127,487,607,751,8191,12241],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h35 : ¬Seed257Restricted.possible {37,61} s35 := by
  apply Seed257Restricted.cut {37,61} 15 0xb88d82f833730a6393e6220e30a30a20a000a63288c32b2c200 _ [s34] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h34

end Seven257Post31Only61
