import Seven257Restricted
import Seven257Post31Only37G86
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s261 : S := (63488,[13,31,73,191,1523,8191],42)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h261 : ¬Seed257Restricted.possible {37,61} s261 := by
  apply Seed257Restricted.cut {37,61} 15 0xfa722620298a20a22028888ca038a0a03e08e20e230e30a20ba02a000e328282a0a0288cca228801 _ [s259] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h259

def s262 : S := (1524,[13,31,73,191,1523],29)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h262 : ¬Seed257Restricted.possible {37,61} s262 := by
  apply Seed257Restricted.cut {37,61} 16 0x2be4e3632320e10e28daa28698a02980c0b829a08b2028a820a3230e220002e288224a690a76900 _ [s261,s260] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h261,h260⟩

def s263 : S := (99356672,[13,73,127,191,1487,8191,131071,1048573],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h263 : ¬Seed257Restricted.possible {37,61} s263 := by
  apply Seed257Restricted.cut {37,61} 11 0x2ce2384a3283a0a068e0e810e29a0a028a0b1a28a0428ca6828a0a07c29e2a40a800aa0aa0000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
