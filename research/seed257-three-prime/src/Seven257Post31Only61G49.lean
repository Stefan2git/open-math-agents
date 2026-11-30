import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s147 : S := (16777184,[3,13,127,6007,9661,15607,524287],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h147 : ¬Seed257Restricted.possible {37,61} s147 := by
  apply Seed257Restricted.cut {37,61} 14 0x28aa068a38a01faa800a28a000a2a6288c0ec1c38e283e002a0a6aa80029aaa000000 _ [] (by decide +kernel)
  simp

def s148 : S := (2473454,[13,6007,48767,131071,249727,524221,524287,2473453],122)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h148 : ¬Seed257Restricted.possible {37,61} s148 := by
  apply Seed257Restricted.cut {37,61} 14 0x3f838c6a230ce903a0830f829e80e803a2c00e63868ce10f37e133e2220a00 _ [] (by decide +kernel)
  simp

def s149 : S := (524222,[13,6007,48767,131071,154591,249727,524221],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h149 : ¬Seed257Restricted.possible {37,61} s149 := by
  apply Seed257Restricted.cut {37,61} 14 0xa2689e803e0e30e31a429ce1ca60a842a138df39ce381e2980e2ca02a01e40e83882903890e9838c3380 _ [s148] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h148

end Seven257Post31Only61
