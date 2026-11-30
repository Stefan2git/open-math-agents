import Seven257Restricted
import Seven257Post31Only37G93
import Seven257Post31Only37G94
import Seven257Post31Only37G98
import Seven257Post31Only37G104
import Seven257Post31Only37G108
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s327 : S := (97928,[73,103,8191,49141,63487,97927],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h327 : ¬Seed257Restricted.possible {37,61} s327 := by
  apply Seed257Restricted.cut {37,61} 15 0xe9a60a8139e7a60c029288fe600a983b293838c429e4e6689a6920c0290a630288e0884 _ [s326] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h326

def s328 : S := (63488,[31,73,103,8191,12241,49141],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h328 : ¬Seed257Restricted.possible {37,61} s328 := by
  apply Seed257Restricted.cut {37,61} 16 0x2888c8a20a220a20a20a22003e0a70a20ce220e2230e30e20ca22230a22228888a000 _ [s281,s284,s294,s314] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h281,h284,h294,h314⟩

def s329 : S := (49142,[31,73,103,8191,12241,24571],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h329 : ¬Seed257Restricted.possible {37,61} s329 := by
  apply Seed257Restricted.cut {37,61} 13 0x3ce9838388834a738338830e23228888a200e2230a232388283383a02880e22282c38288c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
