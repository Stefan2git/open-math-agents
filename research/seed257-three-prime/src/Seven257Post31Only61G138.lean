import Seven257Restricted
import Seven257Post31Only61G126
import Seven257Post31Only61G135
import Seven257Post31Only61G137
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s414 : S := (16382,[61,47,103,4831,6143,8191],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h414 : ¬Seed257Restricted.possible {37,61} s414 := by
  apply Seed257Restricted.cut {37,61} 16 0xf8e20e23028a8828880ee202e20e2038c0a22332882888284e2202888ce88028888e880e040a2680 _ [s379,s380,s405] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h379,h380,h405⟩

def s415 : S := (6144,[61,47,103,4831,6143],39)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h415 : ¬Seed257Restricted.possible {37,61} s415 := by
  apply Seed257Restricted.cut {37,61} 14 0x2b79e680e3288000e88838288da8000f3299ce20a22884e1a389a0938ca098a224a028029e20a2628228800 _ [s414,s407,s413,s412] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h414,h407,h413,h412⟩

def s416 : S := (524222,[61,47,79087,131071,154591,524221],77)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h416 : ¬Seed257Restricted.possible {37,61} s416 := by
  apply Seed257Restricted.cut {37,61} 18 0x3e2930a30e220a27b680288838838a82838e070e2ca12880e7838a7a24c0f0e02ca138380a40e228230 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
