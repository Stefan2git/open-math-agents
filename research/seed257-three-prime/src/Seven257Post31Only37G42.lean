import Seven257Restricted
import Seven257Post31Only37G31
import Seven257Post31Only37G32
import Seven257Post31Only37G39
import Seven257Post31Only37G41
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s126 : S := (7592,[13,73,127,191,3967,6143],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h126 : ¬Seed257Restricted.possible {37,61} s126 := by
  apply Seed257Restricted.cut {37,61} 14 0xe22788a099a428892a24ce0e4ca220f2828822880a8800e78983938e1c33880388a200 _ [s96,s95,s118] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h96,h95,h118⟩

def s127 : S := (6144,[13,73,127,191,3967,6143],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h127 : ¬Seed257Restricted.possible {37,61} s127 := by
  apply Seed257Restricted.cut {37,61} 14 0xec282cc69c2a0e0ce038a21e29290b2c4a2283880f0e6288300a23288240 _ [s126,s125,s124] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h126,h125,h124⟩

def s128 : S := (18542,[13,4583,7933,8191,18541],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h128 : ¬Seed257Restricted.possible {37,61} s128 := by
  apply Seed257Restricted.cut {37,61} 13 0x38e7c0b0a8829c388938cd38df0e224e334c28da70a248a2038e3308c3880e6282332281 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
