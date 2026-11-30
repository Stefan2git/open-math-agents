import Seven257Restricted
import Seven257Post31Only61G64
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s195 : S := (499712,[751,1663,9661,131071,195071,262111,499711],101)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h195 : ¬Seed257Restricted.possible {37,61} s195 := by
  apply Seed257Restricted.cut {37,61} 15 0x389a7e0e30e28381ce3203e0e7832828c1ca7e0e31a630a600a223284a4288d20 _ [] (by decide +kernel)
  simp

def s196 : S := (195072,[3,61,127,751,1663,8191,9661,131071],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h196 : ¬Seed257Restricted.possible {37,61} s196 := by
  apply Seed257Restricted.cut {37,61} 14 0xf7888e288a82802a02b80a02a38a8300ac0aa02a0003888a220aa08ac2000 _ [s192] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h192

def s197 : S := (1048574,[3,61,1663,9661,131071,190753,524221,524287],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h197 : ¬Seed257Restricted.possible {37,61} s197 := by
  apply Seed257Restricted.cut {37,61} 16 0x29ce4e61f2a2129988ea03a4f28699293c0a9e8800aa02a00a28300e23840e278ca138838cc388a0a223800 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
