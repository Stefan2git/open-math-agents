import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s156 : S := (405782,[127,751,16381,131071,231871,405781],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h156 : ¬Seed257Restricted.possible {37,61} s156 := by
  apply Seed257Restricted.cut {37,61} 17 0x3be300fa60a63ca0288ca0a00e790e0e3803a00e3a6e0e2800e0a0298a203978a22880b0d830a0e320 _ [] (by decide +kernel)
  simp

def s157 : S := (3624,[13,127,751,1951,3623],39)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h157 : ¬Seed257Restricted.possible {37,61} s157 := by
  apply Seed257Restricted.cut {37,61} 19 0xa629a8d28ca0a33828828e200a812a439f928600a6228238c8a200e3382628c72288380b03888a208c62820 _ [s156] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h156

def s158 : S := (249728,[3,1951,16381,26407,131071,226801],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h158 : ¬Seed257Restricted.possible {37,61} s158 := by
  apply Seed257Restricted.cut {37,61} 14 0x39a0ca1a228f3280292838708e20f8df284c3e0388e09298e62873802a028a80a00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
