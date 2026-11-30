import Seven257Restricted
import Seven257Post31Only37G6
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s21 : S := (33548288,[73,127,1663,7927,16381,24481,1048573,4194271,6290047],126)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h21 : ¬Seed257Restricted.possible {37,61} s21 := by
  apply Seed257Restricted.cut {37,61} 11 0xf2ca03a4f2c0e3c029a6284e370e298289a4e0298ca3000f929da4299a0e8038dcce8a00a82a8000 _ [s20] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h20

def s22 : S := (6290048,[73,127,1663,7927,16381,24481,49141,1048573,4194271],119)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h22 : ¬Seed257Restricted.possible {37,61} s22 := by
  apply Seed257Restricted.cut {37,61} 11 0x29a4a6a0d290e338c4f380a73c2c1e283838a0e078e1e2840 _ [] (by decide +kernel)
  simp

def s23 : S := (4194272,[73,127,1663,7927,16381,24481,49141,131071,1048573],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h23 : ¬Seed257Restricted.possible {37,61} s23 := by
  apply Seed257Restricted.cut {37,61} 13 0x3a6280e881f38ce1e34a4e038a20799a340a33838a0e28068a138f1a284e00e830 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
