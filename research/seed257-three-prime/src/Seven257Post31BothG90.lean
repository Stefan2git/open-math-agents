import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s270 : S := (591654494,[3,37,61,131071,786271,1048447,1048573,1685503],106)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h270 : ¬Seed257Restricted.possible {37,61} s270 := by
  apply Seed257Restricted.cut {37,61} 12 0x3d8ca230e381e2828838c3e338e0ab02a02a80a8000a8f2a08a820000 _ [] (by decide +kernel)
  simp

def s271 : S := (465567744,[3,37,61,131071,786271,1048447,1048573,1685503],106)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h271 : ¬Seed257Restricted.possible {37,61} s271 := by
  apply Seed257Restricted.cut {37,61} 12 0xee3287a28c43b00a3a0a8003a7870a0a60b280b288c3c0a232828a010 _ [s270] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h270

def s272 : S := (402650112,[3,37,61,131071,786271,1048447,1048573,1685503],106)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h272 : ¬Seed257Restricted.possible {37,61} s272 := by
  apply Seed257Restricted.cut {37,61} 12 0xe88a028a328c80289e32878ca180f8398a00798a7929382a1e4a4e0c0a6982898a010 _ [s271] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h271

end Seven257Post31Both
