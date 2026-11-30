import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s456 : S := (7157504,[3,73,383,524287,1048447,1685503,2031103,4194271],115)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h456 : ¬Seed257Restricted.possible {37,61} s456 := by
  apply Seed257Restricted.cut {37,61} 11 0x3f8c28b281e03e0e300fe03e0e303e0e30e3280e200e7a029a680a803e0a0a3029ca038ca0c28ca0e0a0a200 _ [] (by decide +kernel)
  simp

def s457 : S := (2031104,[3,73,383,131071,524287,1048447,1685503,2031103],110)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h457 : ¬Seed257Restricted.possible {37,61} s457 := by
  apply Seed257Restricted.cut {37,61} 13 0xe69838e7a4c39d8a02828884a7f838c03a680e98a4a802a20c00e273878d298a0a0e23000 _ [s456] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h456

def s458 : S := (3145722,[3,73,823,3967,131071,524287,1568767,2096893],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h458 : ¬Seed257Restricted.possible {37,61} s458 := by
  apply Seed257Restricted.cut {37,61} 13 0x39a362981b780a6f8038ca20e8039e3929288980b38c0e38280a22838288f82a800a8a80038a83000e32a00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
