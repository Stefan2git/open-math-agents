import Seven257Restricted
import Seven257Post31BothG41
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s126 : S := (262112,[3,127,1951,8191,61561,98047],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h126 : ¬Seed257Restricted.possible {37,61} s126 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a69e2a20293298ca0fa03a300e8a0028a1c00fe00a3328cccf33328ca0802b00 _ [] (by decide +kernel)
  simp

def s127 : S := (61562,[3,127,383,1951,8191,61561],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h127 : ¬Seed257Restricted.possible {37,61} s127 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a26e4e60fe00aa9ca02800a929288a0a698298e02f800002cf2c8f82e0e200eb000a88a82a802a800100 _ [s125,s124,s123,s126] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h125,h124,h123,h126⟩

def s128 : S := (131072,[383,1951,8191,30781,48767,131071],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h128 : ¬Seed257Restricted.possible {37,61} s128 := by
  apply Seed257Restricted.cut {37,61} 17 0x3ba0a1339e980e7a603e0ce08ca6a4a0292830a79838c0f8c288c33838838803e0e20a20a2038840 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
