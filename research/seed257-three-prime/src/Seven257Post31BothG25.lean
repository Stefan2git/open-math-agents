import Seven257Restricted
import Seven257Post31BothG23
import Seven257Post31BothG24
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s75 : S := (6344,[13,37,61,127,2297],29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h75 : ¬Seed257Restricted.possible {37,61} s75 := by
  apply Seed257Restricted.cut {37,61} 17 0x38b38ca0a0ca22102e20ca61e38228832882828220b98d28888382880a28800e269228888a20a03a200 _ [s72,s74] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h72,h74⟩

def s76 : S := (2298,[3,13,37,61,127,383],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h76 : ¬Seed257Restricted.possible {37,61} s76 := by
  apply Seed257Restricted.cut {37,61} 15 0xa2327c8a2320e220e48e628288284288c8ca22208e820a22388c88a0c8e28820a882a20000 _ [s71] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h71

def s77 : S := (150344,[3,13,15607,98047,131071,150343],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h77 : ¬Seed257Restricted.possible {37,61} s77 := by
  apply Seed257Restricted.cut {37,61} 13 0x38ea4e61a480e3696ca0a0e21a24a1c29e280a81e9e60fa8002cb0a313a20a0ea0281c0a200 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
