import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s120 : S := (4194272,[61,4831,6007,24571,26407,524221,524287,4194271],116)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h120 : ¬Seed257Restricted.possible {37,61} s120 := by
  apply Seed257Restricted.cut {37,61} 14 0x39dca628221a780f8c38e80fcfc38c0e323e390f80e8380038e4a6280e80e68829a03803a0ce8e02c0f8000 _ [] (by decide +kernel)
  simp

def s121 : S := (499712,[61,4831,6007,24571,26407,131071,262111],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h121 : ¬Seed257Restricted.possible {37,61} s121 := by
  apply Seed257Restricted.cut {37,61} 14 0xe87283838ca0f800e28870e89829393e0fc38a0a20e33810a34e3838a204298b313dc280 _ [s120] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h120

def s122 : S := (786272,[61,6007,8191,24571,26407,131071,154591],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h122 : ¬Seed257Restricted.possible {37,61} s122 := by
  apply Seed257Restricted.cut {37,61} 13 0x3889fe630a668288288a0a00a840e632c284bf828b03829e3700e2e0a04298cb03cc20 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
