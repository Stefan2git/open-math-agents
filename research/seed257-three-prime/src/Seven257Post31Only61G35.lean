import Seven257Restricted
import Seven257Post31Only61G34
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s105 : S := (6008,[13,19,127,191,487,6007],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h105 : ¬Seed257Restricted.possible {37,61} s105 := by
  apply Seed257Restricted.cut {37,61} 20 0xa992b280a20e88a1292f3838878e00e34a0333838380a12bca080a810e9629328280 _ [s104] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h104

def s106 : S := (625664,[13,47,487,19423,131071,388111,524287],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h106 : ¬Seed257Restricted.possible {37,61} s106 := by
  apply Seed257Restricted.cut {37,61} 13 0x29a24a0e879a439ce2828a069029290a93983e08a0e0e270e0a2038980e363983838888ca00 _ [] (by decide +kernel)
  simp

def s107 : S := (155384,[13,47,127,191,487,19423,131071],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h107 : ¬Seed257Restricted.possible {37,61} s107 := by
  apply Seed257Restricted.cut {37,61} 14 0xa63279e60c38a380ce338288792873980b88a00bcaa002a000 _ [s106] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h106

end Seven257Post31Only61
