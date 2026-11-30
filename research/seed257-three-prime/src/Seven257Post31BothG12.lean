import Seven257Restricted
import Seven257Post31BothG10
import Seven257Post31BothG11
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s36 : S := (524288,[3,13,127,487,887,16381,131071,524287],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h36 : ¬Seed257Restricted.possible {37,61} s36 := by
  apply Seed257Restricted.cut {37,61} 17 0xa8283b2a82d3ca780a20a26cf2c00ea07aa800000038e18cf0a62a0838a3010 _ [s33,s32,s35] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h33,h32,h35⟩

def s37 : S := (131072,[3,13,127,487,887,16381,131071],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h37 : ¬Seed257Restricted.possible {37,61} s37 := by
  apply Seed257Restricted.cut {37,61} 15 0xa3388299ce0299ce0a218a1e370e28e0f18a138da42a284e3623a2a01c0b24b60e000 _ [s36] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h36

def s38 : S := (405158,[3,13,127,887,8191,15583],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h38 : ¬Seed257Restricted.possible {37,61} s38 := by
  apply Seed257Restricted.cut {37,61} 11 0x38a0e2882c33a0880e2838e30b0a0e8220388ac3328800b80 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
