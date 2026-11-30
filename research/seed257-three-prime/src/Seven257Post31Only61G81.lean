import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s243 : S := (1178642,[13,127,18013,131071,1048447,1048573,1178641],98)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h243 : ¬Seed257Restricted.possible {37,61} s243 := by
  apply Seed257Restricted.cut {37,61} 12 0x29a80cce80a80f9b8a038ce129c0388e1c8e83298723802a1a82840 _ [] (by decide +kernel)
  simp

def s244 : S := (1004744,[13,61,127,8191,9661,18013,131071,524287],89)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h244 : ¬Seed257Restricted.possible {37,61} s244 := by
  apply Seed257Restricted.cut {37,61} 16 0xa7a9078dc8a330a0a21e6a1c02e3282a0a80028a2280ac028d0e328797380e280 _ [s243] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h243

def s245 : S := (499712,[13,61,127,8191,9661,18013,131071],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h245 : ¬Seed257Restricted.possible {37,61} s245 := by
  apply Seed257Restricted.cut {37,61} 16 0xa6938389e60e393ce0e30e028729f680a828a038a043a64a70a7280a3380a370388a0d2889800ab00 _ [s244] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h244

end Seven257Post31Only61
