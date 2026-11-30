import Seven257Restricted
import Seven257Post31Only37G45
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s138 : S := (49142,[31,191,8191,9343,26407,49141],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h138 : ¬Seed257Restricted.possible {37,61} s138 := by
  apply Seed257Restricted.cut {37,61} 15 0x39a64f8289a0c0e628283a03c3c83388a0c840e20a69e338282782038a0a0a08a220288880 _ [s137,s136] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h137,h136⟩

def s139 : S := (16382,[31,191,3301,6143,8191,9343],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h139 : ¬Seed257Restricted.possible {37,61} s139 := by
  apply Seed257Restricted.cut {37,61} 16 0x3e738cce0280e280c2e80e7a12832838c80e2322880e20389de0e73830e24de40e30e220 _ [s135,s138] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h135,h138⟩

def s140 : S := (131072,[31,4583,8191,9343,26407,131071],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h140 : ¬Seed257Restricted.possible {37,61} s140 := by
  apply Seed257Restricted.cut {37,61} 16 0x3e3398388382898a1c388292399cce27330e2281a4a238732828730ca633200a678e0e4a6483d88c388880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
