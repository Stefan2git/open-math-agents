import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s57 : S := (23768,[73,3301,8191,12241,23767],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h57 : ¬Seed257Restricted.possible {37,61} s57 := by
  apply Seed257Restricted.cut {37,61} 14 0x2e224a678a0a63ca22028a4a0a0e208c038f9ccc830e3330e783cca08388c38882888381e2840 _ [] (by decide +kernel)
  simp

def s58 : S := (16382,[73,2971,3301,12241,16381],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h58 : ¬Seed257Restricted.possible {37,61} s58 := by
  apply Seed257Restricted.cut {37,61} 17 0x3889fcc3a660f830e68983280329cb30c38de30e6283870e4e0e0e0cd288c88980a662938398a01 _ [] (by decide +kernel)
  simp

def s59 : S := (52814,[2971,6121,8191,9343,26407],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h59 : ¬Seed257Restricted.possible {37,61} s59 := by
  apply Seed257Restricted.cut {37,61} 16 0x3e6929e20ce0a00a78833ca4a0ca1e4a60398c298ddce0a20e02888c3884a22220a2220 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
