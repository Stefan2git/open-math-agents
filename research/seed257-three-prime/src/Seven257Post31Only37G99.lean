import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s297 : S := (8126432,[73,103,97927,253951,524221,524287,4194271,6290047],126)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h297 : ¬Seed257Restricted.possible {37,61} s297 := by
  apply Seed257Restricted.cut {37,61} 10 0x29ce73e0a6838a280029e0a286838a2800f2a028e000ffe003f0a3803f0a380e83028a0e80b20b22800 _ [] (by decide +kernel)
  simp

def s298 : S := (6290048,[73,103,49141,97927,253951,524221,524287,4194271],119)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h298 : ¬Seed257Restricted.possible {37,61} s298 := by
  apply Seed257Restricted.cut {37,61} 12 0x3ff832c00fcf02cf800a28a02a802a0a00e3388b02cf803f0a02a0a0a300e3284 _ [] (by decide +kernel)
  simp

def s299 : S := (524288,[73,103,49141,97927,131071,253951,524221,524287],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h299 : ¬Seed257Restricted.possible {37,61} s299 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e79a693fa03a0e00e0e2280000e9838e23038ce32c068a0b1288a0f81e439ce03882881 _ [s298,s297] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h298,h297⟩

end Seven257Post31Only37
