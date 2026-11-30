import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s501 : S := (2029568,[751,61561,131071,391711,1048447,1048573,2029567],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h501 : ¬Seed257Restricted.possible {37,61} s501 := by
  apply Seed257Restricted.cut {37,61} 14 0x3a0f8c38c229a630e30cc3a1cca2200a228c280f39a7a0a300a633838a003b3f0a40e328c0a33030a223634 _ [] (by decide +kernel)
  simp

def s502 : S := (492488,[751,991,8191,61561,131071,391711],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h502 : ¬Seed257Restricted.possible {37,61} s502 := by
  apply Seed257Restricted.cut {37,61} 16 0xe6799a429e3770a26630e2773879883833828842999e670e628284a6898038a637038a62802c80e88220 _ [s501] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h501

def s503 : S := (524222,[751,991,12241,61561,131071,262111],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h503 : ¬Seed257Restricted.possible {37,61} s503 := by
  apply Seed257Restricted.cut {37,61} 18 0x29a78ca2281a5a22838ce06d73e83a0e00e284a238691e4e200ca240b33299f8380e220ca1a4e00a4 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
