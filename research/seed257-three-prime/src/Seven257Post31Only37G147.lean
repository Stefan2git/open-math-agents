import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s441 : S := (63488,[31,73,383,823,8191,49141],54)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h441 : ¬Seed257Restricted.possible {37,61} s441 := by
  apply Seed257Restricted.cut {37,61} 16 0x3ca0e08dce320e3230e0cce9829389c38c33882888c3832888380a328a0e00 _ [] (by decide +kernel)
  simp

def s442 : S := (262112,[823,8191,47491,49141,131071,149503],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h442 : ¬Seed257Restricted.possible {37,61} s442 := by
  apply Seed257Restricted.cut {37,61} 13 0x38ce320a7c38e4a6028c0f338fc8d3889c039f330e83ce08393980a7383338298c03ce60e280a3280288a080 _ [] (by decide +kernel)
  simp

def s443 : S := (120158,[73,823,8191,47491,49141],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h443 : ¬Seed257Restricted.possible {37,61} s443 := by
  apply Seed257Restricted.cut {37,61} 17 0xb338f23700a78838a630e8698e31c0a234a4a22270328cc828ca0e08a20380e383822883888282880 _ [s442] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h442

end Seven257Post31Only37
