import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s72 : S := (9398,[13,61,2297,8191,9397],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h72 : ¬Seed257Restricted.possible {37,61} s72 := by
  apply Seed257Restricted.cut {37,61} 16 0x3a4a86a21ca24e8038b82929a0a080e333282838822a208029e6c0e4a33820a8824a22068d30 _ [] (by decide +kernel)
  simp

def s73 : S := (27257984,[13,61,9187,16381,37591,131071,1048573],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h73 : ¬Seed257Restricted.possible {37,61} s73 := by
  apply Seed257Restricted.cut {37,61} 16 0x3b30a30a331e70f3386ce1a243bf2b3a4e92800e6e2800029ca628782e3078b8100e38a1ce4a270b60e28000 _ [] (by decide +kernel)
  simp

def s74 : S := (15392,[13,37,61,127,8191,9187],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h74 : ¬Seed257Restricted.possible {37,61} s74 := by
  apply Seed257Restricted.cut {37,61} 18 0xa269a2698e080f88a381e28798cb810a838388292883838c8e328048288890e28a288002888cce200 _ [s73] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h73

end Seven257Post31Both
