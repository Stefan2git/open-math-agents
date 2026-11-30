import Seven257Restricted
import Seven257Post31BothG65
import Seven257Post31BothG66
import Seven257Post31BothG68
import Seven257Post31BothG69
import Seven257Post31BothG70
import Seven257Post31BothG75
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s228 : S := (384,[3,13,37,61,127,383],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h228 : ¬Seed257Restricted.possible {37,61} s228 := by
  apply Seed257Restricted.cut {37,61} 19 0x3a6980a328288a0a202a043a22880a273c38e028a0a00a100000 _ [s211,s208,s207,s197,s198,s206,s209,s210,s225,s227] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h211,h208,h207,h197,h198,h206,h209,h210,h225,h227⟩

def s229 : S := (184112,[37,61,311,8191,48767,131071],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h229 : ¬Seed257Restricted.possible {37,61} s229 := by
  apply Seed257Restricted.cut {37,61} 14 0x399a60e270a20e6228738320e298383387383228880a22220 _ [] (by decide +kernel)
  simp

def s230 : S := (48768,[37,61,311,8191,48767],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h230 : ¬Seed257Restricted.possible {37,61} s230 := by
  apply Seed257Restricted.cut {37,61} 19 0xf88892a269a080e838c38388284aa860a20aa18298a0a4202b838233228280a608a22200a2228800 _ [s229] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h229

end Seven257Post31Both
