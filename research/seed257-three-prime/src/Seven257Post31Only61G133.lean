import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s399 : S := (524222,[61,47,103,4831,49141,131071,524221],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h399 : ¬Seed257Restricted.possible {37,61} s399 := by
  apply Seed257Restricted.cut {37,61} 12 0x38a9830a628828e07e39e00e62c38a00e828284b33283a800a8038b2200 _ [] (by decide +kernel)
  simp

def s400 : S := (770048,[61,47,4831,8191,49141,131071,210943],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h400 : ¬Seed257Restricted.possible {37,61} s400 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e8da4b832e12a1800e8cda4e30a00fc83e24e60e3282980f0e82038e200a30 _ [] (by decide +kernel)
  simp

def s401 : S := (524288,[61,47,4831,8191,49141,131071,210943,524287],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h401 : ¬Seed257Restricted.possible {37,61} s401 := by
  apply Seed257Restricted.cut {37,61} 13 0x29f8e384f0cec2c79228800a78a78390a284b8a02c0a0df4398ce0a62370e82800 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
