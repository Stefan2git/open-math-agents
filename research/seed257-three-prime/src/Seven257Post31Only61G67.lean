import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s201 : S := (1689608,[61,751,115931,131071,1048447,1048573,1689607],106)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h201 : ¬Seed257Restricted.possible {37,61} s201 := by
  apply Seed257Restricted.cut {37,61} 16 0x28ce7a4e3284e392928a1c029a6284e28690a48de20a43e24a4a200f8cdc8ca01a8824 _ [] (by decide +kernel)
  simp

def s202 : S := (33554168,[127,1663,8191,499711,1048573,6152191,7419583,33554167],136)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h202 : ¬Seed257Restricted.possible {37,61} s202 := by
  apply Seed257Restricted.cut {37,61} 14 0x39e3838f80b0b313288a1e5ce69838a270e3039e70f83e0a200ea00ea02c1288a0e1828800 _ [] (by decide +kernel)
  simp

def s203 : S := (6152192,[127,1663,8191,115931,499711,1048573,4194271,6152191],127)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h203 : ¬Seed257Restricted.possible {37,61} s203 := by
  apply Seed257Restricted.cut {37,61} 15 0xe7a0e2038e0e82c2cc2cce07e038df8e13b00ca68282886280e00a728883a0a20ce200290 _ [s202] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h202

end Seven257Post31Only61
