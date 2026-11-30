import Seven257Restricted
import Seven257Post31Only61G72
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s219 : S := (154592,[61,127,1663,8191,9011,154591],63)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h219 : ¬Seed257Restricted.possible {37,61} s219 := by
  apply Seed257Restricted.cut {37,61} 14 0xe3ce0e228803a0a0e38203e0f382880f0a228820a22028a08883e0e22c3380a0e3820a220a2220a00 _ [s218] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h218

def s220 : S := (1048448,[127,1663,4831,8191,131071,499711,524287,576703],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h220 : ¬Seed257Restricted.possible {37,61} s220 := by
  apply Seed257Restricted.cut {37,61} 14 0x29e9a43b32838843e0ccf8a688d03e639c2a0e33840e2a0ac0000fe0a803a03f0a0780e3638e10 _ [] (by decide +kernel)
  simp

def s221 : S := (576704,[127,1663,4831,8191,131071,499711,524287,576703],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h221 : ¬Seed257Restricted.possible {37,61} s221 := by
  apply Seed257Restricted.cut {37,61} 13 0xe62868a039c3cb03a0ca70ea028c29f702888a233ca00a28a6280f80002ca382ca800ac1c0 _ [s220] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h220

end Seven257Post31Only61
