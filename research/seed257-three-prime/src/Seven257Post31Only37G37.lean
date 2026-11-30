import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s111 : S := (1572608,[13,191,6143,16381,18541,63463,131071,1048573],101)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h111 : ¬Seed257Restricted.possible {37,61} s111 := by
  apply Seed257Restricted.cut {37,61} 13 0x2da26929a40a7387899e4cff0e3869a700e28a02a040390a69a20a279dca083029929c0 _ [] (by decide +kernel)
  simp

def s112 : S := (1048574,[13,191,6143,16381,18541,63463,131071,1048573],101)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h112 : ¬Seed257Restricted.possible {37,61} s112 := by
  apply Seed257Restricted.cut {37,61} 14 0xe79e780e384e37f03e0b028cce3380a28c0fc2a007c3c0e23340 _ [s111] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h111

def s113 : S := (18542,[13,191,6143,7933,16381,18541],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h113 : ¬Seed257Restricted.possible {37,61} s113 := by
  apply Seed257Restricted.cut {37,61} 19 0xe2839ca4a0838289a60a0e7a3287380f81ca60398c38ca0a002d230 _ [s112] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h112

end Seven257Post31Only37
