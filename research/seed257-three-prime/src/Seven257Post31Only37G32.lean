import Seven257Restricted
import Seven257Post31Only37G28
import Seven257Post31Only37G29
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s96 : S := (9344,[13,73,127,191,3967,6143,8191],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h96 : ¬Seed257Restricted.possible {37,61} s96 := by
  apply Seed257Restricted.cut {37,61} 18 0x289a269ce2a0e0e30a10a88a09298c8c8039ca0c8ca2200238828a0a08a200e22a082a200 _ [s84,s88] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h84,h88⟩

def s97 : S := (30368,[127,191,7933,8191,24571,30367],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h97 : ¬Seed257Restricted.possible {37,61} s97 := by
  apply Seed257Restricted.cut {37,61} 18 0x3a20e234e982938e138e0a08329cc80e8829a4e6038c3e0e0a60a0e20e2230e30e03830a22221a4a60a630 _ [] (by decide +kernel)
  simp

def s98 : S := (67108352,[13,191,8191,18541,63463,1048573,50320351,67108351],122)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h98 : ¬Seed257Restricted.possible {37,61} s98 := by
  apply Seed257Restricted.cut {37,61} 13 0x28de3384e286a8038da70b4a92830e282932a4a02c3e0a00ac2a02928c838a30a0a20138a20a381a340 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
