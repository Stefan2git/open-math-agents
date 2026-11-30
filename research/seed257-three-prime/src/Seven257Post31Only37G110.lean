import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s330 : S := (507902,[73,103,8191,24481,24571,253951],69)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h330 : ¬Seed257Restricted.possible {37,61} s330 := by
  apply Seed257Restricted.cut {37,61} 17 0x28a0e0a1e2780ea0268380e7839e0c29ce0ce07838cc39c289829cce0c38c383880a2220 _ [] (by decide +kernel)
  simp

def s331 : S := (253952,[73,103,8191,24481,24571,253951],69)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h331 : ¬Seed257Restricted.possible {37,61} s331 := by
  apply Seed257Restricted.cut {37,61} 13 0xea0279e0e0a230a70e60c8298a280b1b98833a4e70e38a0a2801ca600e832888800 _ [s330] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h330

def s332 : S := (210944,[31,73,103,8191,24481,24571],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h332 : ¬Seed257Restricted.possible {37,61} s332 := by
  apply Seed257Restricted.cut {37,61} 11 0xb38ca0ca21838a4a08e6d283828288834298a6a1830f9398f303883a0e0e30c0a22238800 _ [s331] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h331

end Seven257Post31Only37
