import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s213 : S := (81314048,[3,127,16381,149503,524287,8126431,33554167,81314047],129)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h213 : ¬Seed257Restricted.possible {37,61} s213 := by
  apply Seed257Restricted.cut {37,61} 18 0x3ca0a21a60b8a26298ccfaa800fa8c0029a0c38900aa04389dca860299ca62a1c0a3a000 _ [] (by decide +kernel)
  simp

def s214 : S := (799014912,[3,127,16381,149503,524287,33554167,65011447,81314047],132)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h214 : ¬Seed257Restricted.possible {37,61} s214 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e0e30e3281f3838e80e8280e82828803eb1a5a40a9ca00a9ca02e00b9ca02e02e0a00a882c28a02ca0e000 _ [] (by decide +kernel)
  simp

def s215 : S := (81314048,[3,127,191,1663,16381,149503,524287,33554167,65011447],124)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h215 : ¬Seed257Restricted.possible {37,61} s215 := by
  apply Seed257Restricted.cut {37,61} 15 0x29f28890e983838a23288e88cb280000a78cde678deaaa800000e23689b42eaaab0000000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
