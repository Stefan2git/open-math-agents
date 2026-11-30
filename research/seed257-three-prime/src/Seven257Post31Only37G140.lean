import Seven257Restricted
import Seven257Post31Only37G137
import Seven257Post31Only37G139
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s420 : S := (90228,[3,73,103,3967,6121,16381],49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h420 : ¬Seed257Restricted.possible {37,61} s420 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e39a4e0289b03a0b00a2228c80f8828a0028e4cf83338c3a00388a08a22820288a2820a22882803a20ce800 _ [s413,s419] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h413,h419⟩

def s421 : S := (16777184,[73,3967,16381,79103,131071,12535807,16777183],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h421 : ¬Seed257Restricted.possible {37,61} s421 := by
  apply Seed257Restricted.cut {37,61} 15 0x38a382880ca783a383880a69a63280e02898c8a2033880388e4e620e30f8c3ca2029387288388800 _ [] (by decide +kernel)
  simp

def s422 : S := (126944,[73,3967,6121,16381,79103],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h422 : ¬Seed257Restricted.possible {37,61} s422 := by
  apply Seed257Restricted.cut {37,61} 12 0xba0388e038ca20e800e72338828a028a0a028a0e01fb8902a680b3838c038ca1a5a4289290a3369983830 _ [s421] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h421

end Seven257Post31Only37
