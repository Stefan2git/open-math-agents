import Seven257Restricted
import Seven257Post31BothG44
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s135 : S := (249728,[3,13,8191,9397,98047,131071,249727],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h135 : ¬Seed257Restricted.possible {37,61} s135 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a4a278290a689e0289e0b038a2788d3a298980bce63b0000e37298a1a622802a22a20028a80a804e89a000 _ [] (by decide +kernel)
  simp

def s136 : S := (196584,[3,13,1951,8191,9397,98047,131071],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h136 : ¬Seed257Restricted.possible {37,61} s136 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a0ce21a2c790a2c78939c2ccce1e2370a4a790a792981a7c02ea20040 _ [s134,s135] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h134,h135⟩

def s137 : S := (131072,[3,13,1951,8191,9397,98047],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h137 : ¬Seed257Restricted.possible {37,61} s137 := by
  apply Seed257Restricted.cut {37,61} 12 0x29898a8e22093dc8cc3e0a24e2a06f00b0e2ca0280b24ac32a083900 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
