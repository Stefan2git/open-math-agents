import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s297 : S := (15608,[19,751,823,8191,12241,15607],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h297 : ¬Seed257Restricted.possible {37,61} s297 := by
  apply Seed257Restricted.cut {37,61} 16 0x2d8e1a66338de82838730a203e2899c0a20e6333283820298ca0a0a2208a22202888728cc80 _ [] (by decide +kernel)
  simp

def s298 : S := (12535808,[19,1951,6007,16381,524287,1685503,4194271,12535807],123)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h298 : ¬Seed257Restricted.possible {37,61} s298 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a3a069370e7387f228980e2380a24a7cce298028e806a0a1390a69039e0a300 _ [] (by decide +kernel)
  simp

def s299 : S := (3995648,[19,6007,6121,16381,131071,524287,1685503,3995647],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h299 : ¬Seed257Restricted.possible {37,61} s299 := by
  apply Seed257Restricted.cut {37,61} 12 0x388e398c0a4f82829839e4ca600f8ce23281a4b60298ca628038ca00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
