import Seven257Restricted
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s54 : S := (8192,[443,1951,3301,6143],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h54 : ¬Seed257Restricted.possible {37,61} s54 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e20a4ca7320e3231a4ca78d9829880a78889388938d88e0a224f98c2828939028898a0298a08298c880 _ [] (by decide +kernel)
  simp

def s55 : S := (6144,[443,1951,3301,6143],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h55 : ¬Seed257Restricted.possible {37,61} s55 := by
  apply Seed257Restricted.cut {37,61} 13 0xe78a1a4e2873980a220a632838382028dde8d838a1c20a7a0298e139823880a222202888a0ca204 _ [s54] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h54

def s56 : S := (1048574,[13,127,1951,10627,131071,524287,1048447],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h56 : ¬Seed257Restricted.possible {37,61} s56 := by
  apply Seed257Restricted.cut {37,61} 15 0x2e620a0e8a24f290a6280a218a0a1380e6e4a038e00e2830 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
