import Seven257Restricted
import Seven257Post31Only37G69
import Seven257Post31Only37G76
import Seven257Post31Only37G77
import Seven257Post31Only37G78
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s237 : S := (3405824,[3,127,191,1663,16381,131071,149503,253951,524287],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h237 : ¬Seed257Restricted.possible {37,61} s237 := by
  apply Seed257Restricted.cut {37,61} 15 0xa6a8138da4a3e4e34ee88042a8100f8c29e69ea000ea800a2790ac2c2ca02a0a0a28028038cce38000 _ [s207,s208,s230] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h207,h208,h230⟩

def s238 : S := (3047412,[3,127,191,1663,16381,131071,149503,253951,524287],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h238 : ¬Seed257Restricted.possible {37,61} s238 := by
  apply Seed257Restricted.cut {37,61} 14 0xf8293c298e70e80e398398a03a80288b00e28c38a83003c8a32a0c28b007a70f9e26338c0a63ca00000 _ [s237,s232,s236] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h237,h232,h236⟩

def s239 : S := (12189624,[3,127,191,1663,16381,149503,507901,4194271],95)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h239 : ¬Seed257Restricted.possible {37,61} s239 := by
  apply Seed257Restricted.cut {37,61} 12 0x2a0a6789da660a8028b02a0ec0a28028b2a0ab00aa028a000aa00aaa80aa0002aa0000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
