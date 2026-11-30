import Seven257Restricted
import Seven257Post31Only37G32
import Seven257Post31Only37G34
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s114 : S := (16382,[13,73,127,191,6143,7933,8191],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h114 : ¬Seed257Restricted.possible {37,61} s114 := by
  apply Seed257Restricted.cut {37,61} 14 0x2a28a130e20a2cc2890e2a09e320380a38e0288ccca20938888903828a0a0a30a33802a00 _ [s97,s103] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h97,h103⟩

def s115 : S := (24572,[73,127,6143,7933,8191,9931],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h115 : ¬Seed257Restricted.possible {37,61} s115 := by
  apply Seed257Restricted.cut {37,61} 16 0x2a20a22218a1a6893a20a2231ca13e690a279828939803ce60e3028c84e2220e2828228833280a281 _ [] (by decide +kernel)
  simp

def s116 : S := (39728,[13,127,191,6143,7933,8191,9343],66)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h116 : ¬Seed257Restricted.possible {37,61} s116 := by
  apply Seed257Restricted.cut {37,61} 19 0x39ca1f8d39298382888729870f33293829a0e3870e0e200b30e899cc3a03e0c30ec2822880b882c230e1a4 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
