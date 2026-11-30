import Seven257Restricted
import Seven257Post31Only61G17
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s54 : S := (1952,[13,127,191,607,751,1951],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h54 : ¬Seed257Restricted.possible {37,61} s54 := by
  apply Seed257Restricted.cut {37,61} 13 0xa3e02929c289638e38038e20e3a12828838a0a0a2003889839a60a276900 _ [s53] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h53

def s55 : S := (388112,[61,751,1663,19423,262111,388111],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h55 : ¬Seed257Restricted.possible {37,61} s55 := by
  apply Seed257Restricted.cut {37,61} 16 0x3e4e4e28693878da60c3ce1a4e1e282887893898c80e33873886900ca632834e0e63820a8373823880 _ [] (by decide +kernel)
  simp

def s56 : S := (573764,[127,1663,8191,155383,499711,524287,573763],101)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h56 : ¬Seed257Restricted.possible {37,61} s56 := by
  apply Seed257Restricted.cut {37,61} 12 0x3a7e00ec3e300e9cc3e3038c8b01e0e60f83e0e283803e0b828380f828383807828280 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
