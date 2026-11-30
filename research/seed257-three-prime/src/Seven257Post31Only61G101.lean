import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s303 : S := (15608,[19,823,6007,6121,8191,15607],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h303 : ¬Seed257Restricted.possible {37,61} s303 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a0ea02880a6a02a30a788ca2387280288a003b80f98c38c0b338c288388a0a00a22280a32828388388c2800 _ [] (by decide +kernel)
  simp

def s304 : S := (15608,[47,607,823,3061,8191,15607],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h304 : ¬Seed257Restricted.possible {37,61} s304 := by
  apply Seed257Restricted.cut {37,61} 14 0x29b3832b4e439a7802a439290e3693e0cca080e32838228880e322882888280e221 _ [] (by decide +kernel)
  simp

def s305 : S := (11468,[823,1213,1531,8191,11467],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h305 : ¬Seed257Restricted.possible {37,61} s305 := by
  apply Seed257Restricted.cut {37,61} 12 0x38a4e20a26969839a690e7a00a2790a3370a4288ca0a090a3823883380 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
