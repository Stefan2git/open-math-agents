import Seven257Restricted
import Seven257Post31Only61G52
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s159 : S := (131072,[3,151,751,1951,16381,26407,131071],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h159 : ¬Seed257Restricted.possible {37,61} s159 := by
  apply Seed257Restricted.cut {37,61} 15 0xa6699ce283872989289ca61a3538ce0a20a20a21de439a000a6282793382288ea802a003ab0a000 _ [s158] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h158

def s160 : S := (226802,[3,8191,15607,26407,226801],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h160 : ¬Seed257Restricted.possible {37,61} s160 := by
  apply Seed257Restricted.cut {37,61} 10 0x2a0a7e702c0fe02838e0a00a323a702c38e0a038e0a0a200e23828288288e00 _ [] (by decide +kernel)
  simp

def s161 : S := (288384,[3,151,751,8191,15607,26407,131071],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h161 : ¬Seed257Restricted.possible {37,61} s161 := by
  apply Seed257Restricted.cut {37,61} 21 0x299ce20f6286969f80e384e3871e35cc38cc3283830a2230e0e73338cce88283800aa00e23b02a00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
