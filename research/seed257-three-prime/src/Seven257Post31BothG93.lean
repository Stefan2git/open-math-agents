import Seven257Restricted
import Seven257Post31BothG88
import Seven257Post31BothG89
import Seven257Post31BothG91
import Seven257Post31BothG92
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s279 : S := (786432,[3,37,61,823,8191,131071,524287,786271],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h279 : ¬Seed257Restricted.possible {37,61} s279 := by
  apply Seed257Restricted.cut {37,61} 14 0x29f2938e0a800a6bc03b80ac03d39a4a0a21e24e000a7339888e0e888a88200a2e80003eca06e810a8c00 _ [s269,s274,s277,s276] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h269,h274,h277,h276⟩

def s280 : S := (730824,[3,37,61,823,8191,24571,131071,524287],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h280 : ¬Seed257Restricted.possible {37,61} s280 := by
  apply Seed257Restricted.cut {37,61} 16 0x3e4e70cf838df80e83038c330a40b87ce280e33829343e1e224e3338288a028c3838832000 _ [s267,s266,s279,s278] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h267,h266,h279,h278⟩

def s281 : S := (524288,[3,37,61,823,8191,24571,131071],63)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h281 : ¬Seed257Restricted.possible {37,61} s281 := by
  apply Seed257Restricted.cut {37,61} 17 0x38b3339e429288933738f0b38320e0398338a08288888b203888cc0 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
