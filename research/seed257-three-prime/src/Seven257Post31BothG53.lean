import Seven257Restricted
import Seven257Post31BothG51
import Seven257Post31BothG52
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s159 : S := (786432,[3,383,1663,8191,37591,131071,499711,524287],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h159 : ¬Seed257Restricted.possible {37,61} s159 := by
  apply Seed257Restricted.cut {37,61} 15 0xf8338f3280a24e0ca60a22642888ce1e222883870a800e7982a02ca02ca0a2000a2369380 _ [s157,s155,s156] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h157,h155,h156⟩

def s160 : S := (1568768,[1663,37591,131071,374783,524287,1048447,1568767],117)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h160 : ¬Seed257Restricted.possible {37,61} s160 := by
  apply Seed257Restricted.cut {37,61} 13 0x29a60f298ce139a78290f9cc3381a24e40e89e0a2343ccce4e4e039dce0a20e1e4e0a200 _ [] (by decide +kernel)
  simp

def s161 : S := (1048448,[383,1663,37591,131071,374783,524287,1048447],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h161 : ¬Seed257Restricted.possible {37,61} s161 := by
  apply Seed257Restricted.cut {37,61} 12 0xa263237ca4a274a234a23234a78e1392803ce0e320a2231e2270a730a63280e32800 _ [s160] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h160

end Seven257Post31Both
