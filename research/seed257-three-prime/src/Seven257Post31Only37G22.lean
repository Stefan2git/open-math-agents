import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s66 : S := (783422,[127,1663,8191,9343,131071,190207,524287,783421],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h66 : ¬Seed257Restricted.possible {37,61} s66 := by
  apply Seed257Restricted.cut {37,61} 15 0x39a782829cc33f0ea02ca028ce0388a00f0a4e43ccce029e34a70e7280e33804 _ [] (by decide +kernel)
  simp

def s67 : S := (391712,[127,1663,8191,9343,131071,190207,391711],93)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h67 : ¬Seed257Restricted.possible {37,61} s67 := by
  apply Seed257Restricted.cut {37,61} 16 0xa2878a4a0e3c38e70e7303933ccc3a24e70e30288a200388ce384a00e2283879388a20a032880 _ [s66] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h66

def s68 : S := (190208,[127,1663,8191,9343,12241,131071,190207],88)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h68 : ¬Seed257Restricted.possible {37,61} s68 := by
  apply Seed257Restricted.cut {37,61} 14 0xa287dff3280a663328288c00e228dca4a0a203c39e7ca24e0398ca4e0a628380028a1038e0f80a280e080 _ [s67] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h67

end Seven257Post31Only37
