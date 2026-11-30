import Seven257Restricted
import Seven257Post31Only37G34
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s105 : S := (1572512,[13,7933,16381,49141,131071,149503,388111,524287],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h105 : ¬Seed257Restricted.possible {37,61} s105 := by
  apply Seed257Restricted.cut {37,61} 13 0x38cde9829388c80fde703e280a673ce03e0038d38cca820e30c3f0a80ca3200e222380 _ [] (by decide +kernel)
  simp

def s106 : S := (1048574,[13,7933,16381,49141,131071,149503,388111,524287],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h106 : ¬Seed257Restricted.possible {37,61} s106 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e38cc38de27029fa00aa003cce30a81a24e30398ca200f83869e734ca260e000 _ [s105,s104] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h105,h104⟩

def s107 : S := (524288,[13,7933,16381,49141,131071,149503,388111],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h107 : ¬Seed257Restricted.possible {37,61} s107 := by
  apply Seed257Restricted.cut {37,61} 17 0x388a23680a7cce6290a67e0e4ca43903e0a388038db80a02882a0a0a20a04e690a228238280 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
