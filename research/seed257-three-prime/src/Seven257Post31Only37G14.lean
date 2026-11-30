import Seven257Restricted
import Seven257Post31Only37G11
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s42 : S := (1524,[3,13,73,127,383,991],33)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h42 : ¬Seed257Restricted.possible {37,61} s42 := by
  apply Seed257Restricted.cut {37,61} 14 0xe2328328ca0c280a2228c8282c80a2288280a4a22228828282b220280a280 _ [s33] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h33

def s43 : S := (9344,[31,761,1663,6121,8191,9343],60)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h43 : ¬Seed257Restricted.possible {37,61} s43 := by
  apply Seed257Restricted.cut {37,61} 16 0x38cb0a281e30a269288c1b220e82889a221e383828688cca206038e1a6820a0e80e0e08a220288880e3384e0 _ [] (by decide +kernel)
  simp

def s44 : S := (126944,[73,761,1663,12241,126943],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h44 : ¬Seed257Restricted.possible {37,61} s44 := by
  apply Seed257Restricted.cut {37,61} 18 0x29a28c0e38c3e0e0e32800f880e9e4398a2221e7898e232313c0e340e7399ca070a0a21e278328883820b0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
