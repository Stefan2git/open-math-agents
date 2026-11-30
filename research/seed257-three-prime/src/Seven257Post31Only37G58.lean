import Seven257Restricted
import Seven257Post31Only37G57
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s174 : S := (33554168,[3,73,1663,507901,776221,1048573,33548287,33554167],123)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h174 : ¬Seed257Restricted.possible {37,61} s174 := by
  apply Seed257Restricted.cut {37,61} 13 0xa33a4ce43a1ce12988e34a27e0e0a330e3039e33838803cb2c000fcf2b002a28800 _ [s173] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h173

def s175 : S := (33548288,[3,73,1663,16381,507901,776221,1048573,4194271],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h175 : ¬Seed257Restricted.possible {37,61} s175 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e0e4e28382887290fa4288a1a5de23877298f002a80ac02a0a0a280e2800e2828ca00 _ [] (by decide +kernel)
  simp

def s176 : S := (38273024,[3,73,16381,131071,507901,776221,1048573,3405823],115)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h176 : ¬Seed257Restricted.possible {37,61} s176 := by
  apply Seed257Restricted.cut {37,61} 13 0x2a3a4e00e288a304ea02b01e7b80a2438ce3288e00e8e01a2a0a00e92a01288de840b2828c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
