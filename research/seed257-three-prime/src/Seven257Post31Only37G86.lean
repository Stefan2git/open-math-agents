import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s258 : S := (507902,[13,191,1523,131071,149503,253951,262111],88)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h258 : ¬Seed257Restricted.possible {37,61} s258 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e230e30f8da4b9382838039e9393380e778d28c38c38c0288ca0e3038e280a00ca620 _ [] (by decide +kernel)
  simp

def s259 : S := (149504,[13,31,191,1523,8191,131071,149503],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h259 : ¬Seed257Restricted.possible {37,61} s259 := by
  apply Seed257Restricted.cut {37,61} 13 0xfca370f38ca0e31a4300e7c3398cc83a2208c0a672329cc8ce2302a00 _ [s258] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h258

def s260 : S := (131072,[13,73,191,1523,8191,63487,131071],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h260 : ¬Seed257Restricted.possible {37,61} s260 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a1e82c0e36a8038a69a602a02f80a8002a0a0a88a200288a880b00e82c288a80ac02890e3888e200 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
