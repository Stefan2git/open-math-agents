import Seven257Restricted
import Seven257Post31BothG56
import Seven257Post31BothG57
import Seven257Post31BothG58
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s180 : S := (4811648,[3,61,383,1663,37591,131071,262111,1048573],93)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h180 : ¬Seed257Restricted.possible {37,61} s180 := by
  apply Seed257Restricted.cut {37,61} 16 0x388ca28838cce03f982e0e31e33868900ffea00000028898c8ca232288a82a0000 _ [s173,s172,s174,s175] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h173,h172,h174,h175⟩

def s181 : S := (1048574,[3,61,383,1663,37591,131071,262111,524287],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h181 : ¬Seed257Restricted.possible {37,61} s181 := by
  apply Seed257Restricted.cut {37,61} 16 0x3a632e0c80a2626e830a69f800e90e98c8d9838ce230a81a4a0288400 _ [s171,s170] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h171,h170⟩

def s182 : S := (3405824,[3,61,1663,37591,131071,524221,1568767],86)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h182 : ¬Seed257Restricted.possible {37,61} s182 := by
  apply Seed257Restricted.cut {37,61} 13 0x38ea02f808e0e03e4a884b4e0e0f3304b9299c838c289389c28a800e328380 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
