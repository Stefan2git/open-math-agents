import Seven257Restricted
import Seven257Post31Only37G121
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s366 : S := (379502,[31,103,6121,8191,9343,49141],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h366 : ¬Seed257Restricted.possible {37,61} s366 := by
  apply Seed257Restricted.cut {37,61} 15 0xba02828a662238203e24f28dca6233e00a2a000e2283cca02a04e38e02a06dc0388a200 _ [s365] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h365

def s367 : S := (49142,[31,103,6121,8191,9343,49141],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h367 : ¬Seed257Restricted.possible {37,61} s367 := by
  apply Seed257Restricted.cut {37,61} 12 0xe278a18e038ca0a20a0a2282828880a812ce68a1a602cd0e33a213f982cd0e78cd828000 _ [s366] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h366

def s368 : S := (253952,[31,103,6121,6143,9343,16381],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h368 : ¬Seed257Restricted.possible {37,61} s368 := by
  apply Seed257Restricted.cut {37,61} 10 0x3a280a0b2880a3380f29e0a029ce30f0a2800e9398e0c30e228688388a1a60a869838e0a00f00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
