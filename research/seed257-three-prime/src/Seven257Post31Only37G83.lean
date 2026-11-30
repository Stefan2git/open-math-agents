import Seven257Restricted
import Seven257Post31Only37G82
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s249 : S := (507902,[3,191,1663,16381,74167,253951],64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h249 : ¬Seed257Restricted.possible {37,61} s249 := by
  apply Seed257Restricted.cut {37,61} 13 0xe7ec2c80a8238a22028a220a0288a003f80e2380a237a4a670a24e3288338c40e262e8e0000a2288a300 _ [s248] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h248

def s250 : S := (74168,[3,31,191,1663,16381,74167],51)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h250 : ¬Seed257Restricted.possible {37,61} s250 := by
  apply Seed257Restricted.cut {37,61} 14 0xe69a30a08a088a3382884a728689280a68a220a129a0a4a2a0000a228888e3328823eca00a000 _ [s249] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h249

def s251 : S := (3104888,[3,73,1663,16381,63487,388111,524287],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h251 : ¬Seed257Restricted.possible {37,61} s251 := by
  apply Seed257Restricted.cut {37,61} 12 0x289a0a2829e40e38c3a330e6e0e0c28dca0e301ac40b688cac4e0389e6928e300a28840 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
