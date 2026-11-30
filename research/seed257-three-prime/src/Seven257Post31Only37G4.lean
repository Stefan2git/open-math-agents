import Seven257Restricted
import Seven257Post31Only37G1
import Seven257Post31Only37G2
import Seven257Post31Only37G3
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s12 : S := (824,[31,37,127,191,383,823],39)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h12 : ¬Seed257Restricted.possible {37,61} s12 := by
  apply Seed257Restricted.cut {37,61} 18 0xb6a2628800e393828c8a4a779e3238822038e4a0e27d33880e300f8298c382888810c0f88880 _ [s6,s5,s11] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h6,h5,h11⟩

def s13 : S := (384,[3,31,37,103,127,191],29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h13 : ¬Seed257Restricted.possible {37,61} s13 := by
  apply Seed257Restricted.cut {37,61} 17 0x38e0e2230ce320a3230e28880e20e21ce2221ca0a28f2838a2a00ea0000 _ [] (by decide +kernel)
  simp

def s14 : S := (2013458,[73,1663,16381,24481,49141,131071,524287,2013457],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h14 : ¬Seed257Restricted.possible {37,61} s14 := by
  apply Seed257Restricted.cut {37,61} 12 0x39dcf939c69280f838a038a00fce039e0f280e28038ca0a3300a280e28820e98288388388a02838838a20880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
