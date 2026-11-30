import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s264 : S := (49142,[13,127,15583,28387,49141],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h264 : ¬Seed257Restricted.possible {37,61} s264 := by
  apply Seed257Restricted.cut {37,61} 16 0x299a72872829b280a3622838280aa029d282a0a1c28288c8690389a60e8030c _ [] (by decide +kernel)
  simp

def s265 : S := (262112,[13,127,487,6143,28387,131071,262111],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h265 : ¬Seed257Restricted.possible {37,61} s265 := by
  apply Seed257Restricted.cut {37,61} 12 0x2cca21a2688ce1a2800f93b8c0e802ccb306a4a2879da24e84e00e368a4a0a31e3800398a20c0 _ [] (by decide +kernel)
  simp

def s266 : S := (28388,[13,127,487,6143,8191,28387],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h266 : ¬Seed257Restricted.possible {37,61} s266 := by
  apply Seed257Restricted.cut {37,61} 14 0xfe4a0e43a24e38280a029a30e4e0e3828380e23880e20a2f0cc0a10f32323880 _ [s265] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h265

end Seven257Post31Only61
