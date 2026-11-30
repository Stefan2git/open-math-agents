import Seven257Restricted
import Seven257Post31Only37G33
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s102 : S := (1048448,[13,191,8191,18541,49141,63463,131071,524287],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h102 : ¬Seed257Restricted.possible {37,61} s102 := by
  apply Seed257Restricted.cut {37,61} 16 0xfa42a0a1fc3c30289d88ce9239830e628238800e6f83838c70e80a280a21ca60398c288c8ca0a20e00 _ [s99] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h99

def s103 : S := (39728,[13,191,7933,8191,18541,24571],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h103 : ¬Seed257Restricted.possible {37,61} s103 := by
  apply Seed257Restricted.cut {37,61} 18 0xe78e330e3383039ce730e0e7289cc3838e30ac00f8000e388ca0e20e230c0e32320e4a60 _ [s102,s101,s100] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h102,h101,h100⟩

def s104 : S := (3300128,[13,7933,16381,131071,149503,388111,524287,1572511],119)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h104 : ¬Seed257Restricted.possible {37,61} s104 := by
  apply Seed257Restricted.cut {37,61} 15 0x29e60e61a7982987838c0e2939ca1c3838f99290f33338e0a1a4a0e00e690a226928038a22801a84 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
