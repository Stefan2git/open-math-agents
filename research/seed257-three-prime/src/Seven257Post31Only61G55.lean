import Seven257Restricted
import Seven257Post31Only61G53
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s165 : S := (262112,[3,151,751,8191,15607,26407,131071],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h165 : ¬Seed257Restricted.possible {37,61} s165 := by
  apply Seed257Restricted.cut {37,61} 15 0xf8328337838c789c29a60e30a4a21e0e31ce27370298c838ca60a630e30c0 _ [s161] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h161

def s166 : S := (499424,[3,8191,26407,131071,226801,499423],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h166 : ¬Seed257Restricted.possible {37,61} s166 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e84ca68a1828c288a04e89ca63328028ca4ce0b282880388a00b8393829a98d289838c200 _ [] (by decide +kernel)
  simp

def s167 : S := (226802,[3,8191,15607,26407,131071,226801],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h167 : ¬Seed257Restricted.possible {37,61} s167 := by
  apply Seed257Restricted.cut {37,61} 16 0xa6788e7ca70ce480e27829a63288d8ce429a60a4ca260f03803888c8e000 _ [s166] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h166

end Seven257Post31Only61
