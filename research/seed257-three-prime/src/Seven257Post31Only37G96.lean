import Seven257Restricted
import Seven257Post31Only37G95
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s288 : S := (262112,[103,12241,49141,131071,149503,253951,262111],102)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h288 : ¬Seed257Restricted.possible {37,61} s288 := by
  apply Seed257Restricted.cut {37,61} 15 0xa79e303e0e3381e842e0a0c28ccc879c0a60a282830e221e24e0e0c0e79dde03d3379c38c328883888c0 _ [s285,s286,s287] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h285,h286,h287⟩

def s289 : S := (391712,[31,49141,131071,149503,210943,262111,391711],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h289 : ¬Seed257Restricted.possible {37,61} s289 := by
  apply Seed257Restricted.cut {37,61} 18 0x3c8df88288830e23230e21a260a22631ce30a63283e30a24290e3280e23884f770fe20f833038a1c38c280 _ [] (by decide +kernel)
  simp

def s290 : S := (1048448,[8191,49141,131071,149503,210943,253951,524287,783421],133)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h290 : ¬Seed257Restricted.possible {37,61} s290 := by
  apply Seed257Restricted.cut {37,61} 15 0x39e770a688e1e4ce200e379c3f80e283828868939c38038cd288e0c28887890 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
