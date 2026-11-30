import Seven257Restricted
import Seven257Post31Only37G22
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s69 : S := (97928,[127,743,1663,8191,9343,12241],63)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h69 : ¬Seed257Restricted.possible {37,61} s69 := by
  apply Seed257Restricted.cut {37,61} 23 0xe639a222388c3e07938287380f0e3038ca31f0298289f4a0e0c2888c38880a23228828330 _ [s68] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h68

def s70 : S := (524222,[127,1663,6121,9343,131071,262111,380383],93)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h70 : ¬Seed257Restricted.possible {37,61} s70 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e4a7838a60a4e1c298a030e78338ca60e8280a43a0e4e328280a628800e38680 _ [] (by decide +kernel)
  simp

def s71 : S := (262112,[127,1663,6121,9343,11887,131071,262111],88)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h71 : ¬Seed257Restricted.possible {37,61} s71 := by
  apply Seed257Restricted.cut {37,61} 14 0xe69e0e38c393870a6280839e0ca6982930a7288c38e000a68993288de038de639ce310e7c03c3cca3080 _ [s70] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h70

end Seven257Post31Only37
