import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s159 : S := (2373248,[3,18541,63487,131071,524287,1048447,1270531],104)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h159 : ¬Seed257Restricted.possible {37,61} s159 := by
  apply Seed257Restricted.cut {37,61} 12 0x298e20ece030a79a332038ce70b8a02a3000e4b83a0c8de2283800a63393288ca78a00a800 _ [] (by decide +kernel)
  simp

def s160 : S := (1270532,[3,18541,63487,131071,524287,1048447,1270531],104)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h160 : ¬Seed257Restricted.possible {37,61} s160 := by
  apply Seed257Restricted.cut {37,61} 14 0xa338838c9f89e3889c280e800a6332832ccc8dcb20038a0e1a2608fa204e63a85b603e0a4e3000 _ [s159] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h159

def s161 : S := (163479552,[3,191,1663,18541,63487,1048573,2096893,67108351],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h161 : ¬Seed257Restricted.possible {37,61} s161 := by
  apply Seed257Restricted.cut {37,61} 9 0x3e29a00a23228a0c4b71b83928a0a21e438e078cf2828b0a2b0000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
