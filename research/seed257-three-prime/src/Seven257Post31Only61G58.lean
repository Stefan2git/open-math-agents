import Seven257Restricted
import Seven257Post31Only61G51
import Seven257Post31Only61G52
import Seven257Post31Only61G57
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s174 : S := (1952,[3,13,127,151,751,1951],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h174 : ¬Seed257Restricted.possible {37,61} s174 := by
  apply Seed257Restricted.cut {37,61} 14 0xa222e0828789f2828720383e08e32a18a0280388c8a23a0a0000 _ [s155,s157,s173] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h155,h157,h173⟩

def s175 : S := (15494,[13,6007,7243,8191,15493],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h175 : ¬Seed257Restricted.possible {37,61} s175 := by
  apply Seed257Restricted.cut {37,61} 15 0x29a4e0a4cfe2029e980a69283a1ac4a690a4e36930e6280a200e2300ba8202a20e08e02c8a20a2230a00 _ [] (by decide +kernel)
  simp

def s176 : S := (6008,[13,61,127,1811,6007],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h176 : ¬Seed257Restricted.possible {37,61} s176 := by
  apply Seed257Restricted.cut {37,61} 21 0xe783a2288699a488a288e028a2028a21a42938038a681b8c3e3c3e0043e2602888b21288c0e73802828a080 _ [s175] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h175

end Seven257Post31Only61
