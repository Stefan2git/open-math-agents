import Seven257Restricted
import Seven257Post31Only61G89
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s270 : S := (147074,[13,47,127,151,487,8191,24571],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h270 : ¬Seed257Restricted.possible {37,61} s270 := by
  apply Seed257Restricted.cut {37,61} 14 0xa79f0a3869e2039e690e4a4a4a69838280a2200a232888810 _ [s269] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h269

def s271 : S := (786272,[13,47,127,151,487,8191,24571,131071],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h271 : ¬Seed257Restricted.possible {37,61} s271 := by
  apply Seed257Restricted.cut {37,61} 14 0x38ce3381f0a829282a7982a0a130ea686939e7802a800b2a844a389382ca0e28000f8ca20e30e8000 _ [] (by decide +kernel)
  simp

def s272 : S := (131072,[13,47,127,151,487,8191,24571,131071],73)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h272 : ¬Seed257Restricted.possible {37,61} s272 := by
  apply Seed257Restricted.cut {37,61} 13 0xe83a0e0e3280288a20f068928ccca68a628c1a96900b828c28ca07a2623429f39a0ca2338a3002a1000 _ [s271] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h271

end Seven257Post31Only61
