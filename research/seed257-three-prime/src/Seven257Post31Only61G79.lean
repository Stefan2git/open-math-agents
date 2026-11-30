import Seven257Restricted
import Seven257Post31Only61G77
import Seven257Post31Only61G78
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s237 : S := (1664,[3,61,127,151,751,1663],38)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h237 : ¬Seed257Restricted.possible {37,61} s237 := by
  apply Seed257Restricted.cut {37,61} 20 0x3a223a228284a2282887829e0a698cc38a0038a0a0923a821c00e7b2802a0400 _ [s234,s233,s232,s236] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h234,h233,h232,h236⟩

def s238 : S := (31232,[13,151,751,6091,16381,31231],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h238 : ¬Seed257Restricted.possible {37,61} s238 := by
  apply Seed257Restricted.cut {37,61} 16 0x29a4a82a7380e880690f9a6603a80e322828802939860e379a20a220e30a231a4a1a4230e32288380f281 _ [] (by decide +kernel)
  simp

def s239 : S := (6092,[13,61,751,4831,6091],40)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h239 : ¬Seed257Restricted.possible {37,61} s239 := by
  apply Seed257Restricted.cut {37,61} 15 0x28ce31e0fe8de0c28e002990a822a1a4b84a08c0a7826890a3282689280a9b330cc3388c8279838839a4ce01 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
