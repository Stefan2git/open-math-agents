import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s87 : S := (4194272,[3,13,75181,98047,262111,499423,524287,4194271],112)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h87 : ¬Seed257Restricted.possible {37,61} s87 := by
  apply Seed257Restricted.cut {37,61} 15 0x28f33ea80ac01a72938a7ce0b00a3a0f00383e80a800299e69e900aa0a82a00039e0e0a228a80aa00a28000 _ [] (by decide +kernel)
  simp

def s88 : S := (524288,[3,13,75181,98047,131071,262111,499423,524287],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h88 : ¬Seed257Restricted.possible {37,61} s88 := by
  apply Seed257Restricted.cut {37,61} 16 0xfe038ca68393838c288c790a6380e38e60c8c3e80aa402ca0a21289838a2638a300388aa880010 _ [s87] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h87

def s89 : S := (499424,[3,13,75181,98047,131071,262111,499423],88)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h89 : ¬Seed257Restricted.possible {37,61} s89 := by
  apply Seed257Restricted.cut {37,61} 11 0xa299e0e0a228a08038ce4a0a62a802ac013e4e4a632820a1a240 _ [s88] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h88

end Seven257Post31Both
