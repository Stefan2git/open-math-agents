import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s279 : S := (9344,[3,31,73,103,6121,8191],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h279 : ¬Seed257Restricted.possible {37,61} s279 := by
  apply Seed257Restricted.cut {37,61} 13 0x299ca08e2387828838288a188a4a0e6a03a02880e2b280a800a82a000 _ [] (by decide +kernel)
  simp

def s280 : S := (13184,[31,103,6143,9343,12241],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h280 : ¬Seed257Restricted.possible {37,61} s280 := by
  apply Seed257Restricted.cut {37,61} 13 0x39a630b289ce30a7829a40a6800e9cc80ea09c388c8e0d0a4e23828c28820 _ [] (by decide +kernel)
  simp

def s281 : S := (240608,[31,8191,12241,49141,131071,240607],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h281 : ¬Seed257Restricted.possible {37,61} s281 := by
  apply Seed257Restricted.cut {37,61} 18 0x3e0ce1e98398ce0790e78298cc38838388c82888c4e6369280e0a632820a27282823880e22280e2220a220 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
