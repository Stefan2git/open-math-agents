import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s438 : S := (120158,[383,8191,49141,63487,120157],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h438 : ¬Seed257Restricted.possible {37,61} s438 := by
  apply Seed257Restricted.cut {37,61} 16 0x3f8380f8ce1389c30e7a278dcc0e9838029390a4a7283820a224c _ [] (by decide +kernel)
  simp

def s439 : S := (524222,[73,823,49141,63487,98047,131071,262111],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h439 : ¬Seed257Restricted.possible {37,61} s439 := by
  apply Seed257Restricted.cut {37,61} 15 0x29f2e0b828e31b400f4a6a10e3fc2a04a7828828a20b1b28403e8930a7c39029ce0e0338a0a1e72820a40a4 _ [] (by decide +kernel)
  simp

def s440 : S := (98048,[73,823,8191,49141,63487,98047],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h440 : ¬Seed257Restricted.possible {37,61} s440 := by
  apply Seed257Restricted.cut {37,61} 12 0xa6229e08c288893b80a26a01a73838629e20c0e2828282428df9838c20e224a200 _ [s439] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h439

end Seven257Post31Only37
