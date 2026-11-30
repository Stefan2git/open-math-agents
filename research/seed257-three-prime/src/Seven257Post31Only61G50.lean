import Seven257Restricted
import Seven257Post31Only61G49
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s150 : S := (262112,[1951,6007,39623,131071,154591,262111],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h150 : ¬Seed257Restricted.possible {37,61} s150 := by
  apply Seed257Restricted.cut {37,61} 12 0x3ca61e98a098298a0a58a1e43880a269298a0d8298a0e5ca1e2438dcce30ce20388ccc80 _ [] (by decide +kernel)
  simp

def s151 : S := (154592,[1951,6007,8191,39623,131071,154591],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h151 : ¬Seed257Restricted.possible {37,61} s151 := by
  apply Seed257Restricted.cut {37,61} 14 0xe3629e36388da60e0388de08a200e3638c398cc288cc38813f30e30e230a230a20e328280e230a20d0 _ [s150] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h150

def s152 : S := (39624,[3,13,127,1951,4831,6007,8191],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h152 : ¬Seed257Restricted.possible {37,61} s152 := by
  apply Seed257Restricted.cut {37,61} 16 0xf33e830e630c38ca08a20380e2222c34e323283388390a220a2221a2a80c2e04 _ [s149] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h149

end Seven257Post31Only61
