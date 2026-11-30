import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s315 : S := (1048574,[61,103,6007,12241,131071,155383,1048447,1048573],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h315 : ¬Seed257Restricted.possible {37,61} s315 := by
  apply Seed257Restricted.cut {37,61} 13 0x389cf3ca07cf281f438298df38a1c7c2c0e28c038a3280a80aa00a138b0dc0 _ [] (by decide +kernel)
  simp

def s316 : S := (16777184,[103,6007,12241,131071,155383,499711,1048447,16777183],126)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h316 : ¬Seed257Restricted.possible {37,61} s316 := by
  apply Seed257Restricted.cut {37,61} 12 0x3a6329f0e33838e30a23003cca271e038ca21da6698a1c298a00e3732838039e30e30e9838c38c28804 _ [] (by decide +kernel)
  simp

def s317 : S := (499712,[103,6007,8191,12241,131071,155383,499711],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h317 : ¬Seed257Restricted.possible {37,61} s317 := by
  apply Seed257Restricted.cut {37,61} 14 0xe32788a2330e8810e22788e20a179ce20cfe0a623038a230a81382900fc398ca03883880 _ [s316] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h316

end Seven257Post31Only61
