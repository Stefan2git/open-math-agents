import Seven257Restricted
import Seven257Post31BothG87
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s264 : S := (1048574,[3,61,24571,131071,524287,974431,1048447],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h264 : ¬Seed257Restricted.possible {37,61} s264 := by
  apply Seed257Restricted.cut {37,61} 13 0xe289cca6028a12988298c8dcc80e28322238a088a222288880a80b200b8280 _ [s261] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h261

def s265 : S := (974432,[3,61,8191,24571,131071,524287,974431],87)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h265 : ¬Seed257Restricted.possible {37,61} s265 := by
  apply Seed257Restricted.cut {37,61} 17 0xe629828ca07889e2260e37387979b40ea00a80ca22838c3100a223a2202a028832880 _ [s264,s263,s262] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h264,h263,h262⟩

def s266 : S := (974432,[37,61,823,8191,24571,131071,524287,786431],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h266 : ¬Seed257Restricted.possible {37,61} s266 := by
  apply Seed257Restricted.cut {37,61} 12 0x2a08a228780a23c6b0ccc0a2689a2840a78e1e0a2200a6298c289386938cc0f30 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
