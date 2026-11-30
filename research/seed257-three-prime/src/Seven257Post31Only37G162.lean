import Seven257Restricted
import Seven257Post31Only37G149
import Seven257Post31Only37G160
import Seven257Post31Only37G161
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s486 : S := (126944,[3,73,383,823,3967,8191],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h486 : ¬Seed257Restricted.possible {37,61} s486 := by
  apply Seed257Restricted.cut {37,61} 15 0x2889a68e1a286908e0328883e308e20e238ce0e0f302c2e20c03ac8000 _ [s449,s482] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h449,h482⟩

def s487 : S := (120158,[3,383,3967,8191,120157],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h487 : ¬Seed257Restricted.possible {37,61} s487 := by
  apply Seed257Restricted.cut {37,61} 16 0x2a4ce6ce4a8284f8a4a323387903a628ccc32d0e8003a26939e794a00a8389a0a0a2000e82883288ce230a00 _ [] (by decide +kernel)
  simp

def s488 : S := (8192,[3,73,383,823,3967,8191],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h488 : ¬Seed257Restricted.possible {37,61} s488 := by
  apply Seed257Restricted.cut {37,61} 15 0xb8a1a4cfa03a81b2a06902cca002ce328c0e38383a0a22298ca20cf200000 _ [s486,s485,s487] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h486,h485,h487⟩

end Seven257Post31Only37
