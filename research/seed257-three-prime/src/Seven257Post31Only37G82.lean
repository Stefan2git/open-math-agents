import Seven257Restricted
import Seven257Post31Only37G66
import Seven257Post31Only37G67
import Seven257Post31Only37G81
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s246 : S := (95232,[3,31,73,127,191,1663,16381],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h246 : ¬Seed257Restricted.possible {37,61} s246 := by
  apply Seed257Restricted.cut {37,61} 14 0x29e24a29288c92980a8288a10e628280e43e4b29a43c0a22879e43a068a00e4800 _ [s244,s201,s200,s243] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h244,h201,h200,h243⟩

def s247 : S := (79824,[31,73,127,191,16381,79823],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h247 : ¬Seed257Restricted.possible {37,61} s247 := by
  apply Seed257Restricted.cut {37,61} 15 0x2988a0a21a26a22828a001e80b88a632286892739a0a2698292922820388e2000 _ [] (by decide +kernel)
  simp

def s248 : S := (1048574,[3,191,1663,16381,74167,253951,1048573],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h248 : ¬Seed257Restricted.possible {37,61} s248 := by
  apply Seed257Restricted.cut {37,61} 18 0x38e3e00ac4b8e4a1e0298f33878de0b02e660e328a088c328380a4038d29e388c0a4f8ca13dc3a000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
