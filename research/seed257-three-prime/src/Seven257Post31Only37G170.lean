import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s510 : S := (783488,[751,6121,7927,8191,123127,131071,524287],97)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h510 : ¬Seed257Restricted.possible {37,61} s510 := by
  apply Seed257Restricted.cut {37,61} 14 0x39e92b830e628722873800e3a0f38038da88038ca1b8c0a00a629a27029a8039a80a06890 _ [] (by decide +kernel)
  simp

def s511 : S := (12242,[13,37,751,6121,7927,8191],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h511 : ¬Seed257Restricted.possible {37,61} s511 := by
  apply Seed257Restricted.cut {37,61} 14 0xe6293a62e303cc0e266800f282883822880e3228820e36898338882888c3831a260 _ [s510] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h510

def s512 : S := (8192,[13,37,751,6121,7927],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h512 : ¬Seed257Restricted.possible {37,61} s512 := by
  apply Seed257Restricted.cut {37,61} 17 0x38e379ca1c0a82380a238488e1f8e0a288288a0320a268d8f9382828d8202888903988e0290c8 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
