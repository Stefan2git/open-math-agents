import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s33 : S := (4194272,[3,13,127,487,887,16381,131071,1048573],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h33 : ¬Seed257Restricted.possible {37,61} s33 := by
  apply Seed257Restricted.cut {37,61} 14 0x29be2a4a03a60aa128080a6cd0f9802b298e6800e9839a30a628e3c002b28a2b00000 _ [] (by decide +kernel)
  simp

def s34 : S := (33292034,[3,13,127,487,16381,131071,908287,16777183],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h34 : ¬Seed257Restricted.possible {37,61} s34 := by
  apply Seed257Restricted.cut {37,61} 11 0x3fc32ce31e38ce3068a0a281b40b8a000a288a228ce28282a20a80000 _ [] (by decide +kernel)
  simp

def s35 : S := (908288,[3,13,127,487,16381,131071,524287,908287],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h35 : ¬Seed257Restricted.possible {37,61} s35 := by
  apply Seed257Restricted.cut {37,61} 18 0xe38a6888280a2698aa8800f68da028e36a8e800a90b8298a3000a692ca100b2caa02aa8000000 _ [s34] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h34

end Seven257Post31Both
