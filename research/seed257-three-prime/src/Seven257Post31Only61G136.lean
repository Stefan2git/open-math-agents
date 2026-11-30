import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s408 : S := (309824,[61,47,103,4831,6143,16381,131071],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h408 : ¬Seed257Restricted.possible {37,61} s408 := by
  apply Seed257Restricted.cut {37,61} 17 0x3e0e31e28288388e0e301f98f8320f838c029f030e38298c80a4e0e30a0e228a0280 _ [] (by decide +kernel)
  simp

def s409 : S := (7995392,[61,47,4831,6143,16381,131071,210943,524287],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h409 : ¬Seed257Restricted.possible {37,61} s409 := by
  apply Seed257Restricted.cut {37,61} 12 0x298b8ce00e29ce20e039a4a0a13e234e338038ca0a20a398ca0e82803e328a000e2a380bc000 _ [] (by decide +kernel)
  simp

def s410 : S := (524288,[61,47,4831,6143,16381,131071,210943,524287],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h410 : ¬Seed257Restricted.possible {37,61} s410 := by
  apply Seed257Restricted.cut {37,61} 15 0xfa07b292803c388a8281b68e9088dc8e323200e2337e2237038ccc9e0f830a228000 _ [s409] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h409

end Seven257Post31Only61
