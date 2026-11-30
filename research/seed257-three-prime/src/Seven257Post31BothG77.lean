import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s231 : S := (131072,[3,61,127,8191,46027,131071],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h231 : ¬Seed257Restricted.possible {37,61} s231 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e269c3398cc80e6232922886a620e8233dc3e039c8ce233380a02888e7339e0ce00a80be0300ee08a82000 _ [] (by decide +kernel)
  simp

def s232 : S := (786432,[3,61,311,8191,37591,131071,524287],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h232 : ¬Seed257Restricted.possible {37,61} s232 := by
  apply Seed257Restricted.cut {37,61} 17 0x38e0e31e29788a43e0e8a20f38298a038a0030e2290e2300e83882938383883880a260b82c28c688d28830 _ [] (by decide +kernel)
  simp

def s233 : S := (2096894,[3,311,37591,131071,499711,524287,1048447],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h233 : ¬Seed257Restricted.possible {37,61} s233 := by
  apply Seed257Restricted.cut {37,61} 16 0x3a92c7a4a91a29a90ac7e10f878e810a6698a280e881a40e9282a608002a692039a48e0e38428898e4a00 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
