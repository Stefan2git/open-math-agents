import Seven257Restricted
import Seven257Post31BothG58
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s177 : S := (100650624,[3,61,383,1663,262111,1048573,4811647,67108351],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h177 : ¬Seed257Restricted.possible {37,61} s177 := by
  apply Seed257Restricted.cut {37,61} 13 0xabc0a828d0298e36928029e29ca03a203a0a2828a00aa20a2828a80a2a000000 _ [s176] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h176

def s178 : S := (200800772,[3,61,383,131071,262111,1048573,4811647,54493183],115)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h178 : ¬Seed257Restricted.possible {37,61} s178 := by
  apply Seed257Restricted.cut {37,61} 10 0x3cf290a722986a34a600f8288a38ca210f80a2a0e42a802a0a28a80000 _ [] (by decide +kernel)
  simp

def s179 : S := (54493184,[3,61,383,1663,131071,262111,1048573,4811647],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h179 : ¬Seed257Restricted.possible {37,61} s179 := by
  apply Seed257Restricted.cut {37,61} 11 0xe6d39a84fa02a00a843f0fe02b213b21a400a28798a4a680aa02a0bab00000 _ [s177] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h177

end Seven257Post31Both
