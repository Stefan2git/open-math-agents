import Seven257Restricted
import Seven257Post31Only37G140
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s423 : S := (262112,[3,73,3967,6121,13183,262111],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h423 : ¬Seed257Restricted.possible {37,61} s423 := by
  apply Seed257Restricted.cut {37,61} 12 0x28b308e27288a0229fc0ca438a82c1a690fe902a0a0a200e0a62ca03fc0328ca0a1a0a300a62800 _ [] (by decide +kernel)
  simp

def s424 : S := (13184,[3,73,103,3967,6121,8191],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h424 : ¬Seed257Restricted.possible {37,61} s424 := by
  apply Seed257Restricted.cut {37,61} 16 0x2983e3387830a8d2a34e603892938d9ee30288d29280a02900e33832888392883a0288288689a6a000 _ [s420,s422] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h420,h422⟩

def s425 : S := (12242,[3,73,103,3967,6121,8191],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h425 : ¬Seed257Restricted.possible {37,61} s425 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a0a8288e02b802a0a0e18289829e80a2cc2f0a48388380e0a6328282888388a2028000 _ [s424,s423] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h424,h423⟩

end Seven257Post31Only37
