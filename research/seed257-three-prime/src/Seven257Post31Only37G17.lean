import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s51 : S := (262112,[8191,12241,52813,95071,131071,149503],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h51 : ¬Seed257Restricted.possible {37,61} s51 := by
  apply Seed257Restricted.cut {37,61} 10 0x28ce0cca4e269e60e00a2782898398c828880e27c3ce039ca0a20388a02888380 _ [] (by decide +kernel)
  simp

def s52 : S := (149504,[73,8191,12241,52813,95071,131071],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h52 : ¬Seed257Restricted.possible {37,61} s52 := by
  apply Seed257Restricted.cut {37,61} 14 0x38cdf0a6280e3281a2360a6389cc29380a2630a220a2628382820a22230e2220 _ [] (by decide +kernel)
  simp

def s53 : S := (1048448,[73,52813,95071,97927,131071,524287,1048447],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h53 : ¬Seed257Restricted.possible {37,61} s53 := by
  apply Seed257Restricted.cut {37,61} 11 0x398a1e0a633393388e60a0cc298ce02898ce2280a233e004 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
