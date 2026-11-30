import Seven257Restricted
import Seven257Post31BothG9
import Seven257Post31BothG15
import Seven257Post31BothG16
import Seven257Post31BothG22
import Seven257Post31BothG76
import Seven257Post31BothG79
import Seven257Post31BothG80
import Seven257Post31BothG82
import Seven257Post31BothG99
import Seven257Post31BothG101
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s306 : S := (824,[3,3,37,61,823],20)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h306 : ¬Seed257Restricted.possible {37,61} s306 := by
  apply Seed257Restricted.cut {37,61} 20 0xaa263a00b86e2808e438a2330e280e638380a18a2660e30a0a2328822cb0a00000 _ [s298,s297,s305] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h298,h297,h305⟩

def s307 : S := (104,[3,3,13,37,61],14)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h307 : ¬Seed257Restricted.possible {37,61} s307 := by
  apply Seed257Restricted.cut {37,61} 22 0x28888c89a6228880ba3902a0a20e0a2338380a138c83000000 _ [s240,s48,s28,s27,s46,s47,s50,s66,s228,s239] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h240,h48,h28,h27,h46,h47,h50,h66,h228,h239⟩

def s308 : S := (32,[3,3,13,37,61],14)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h308 : ¬Seed257Restricted.possible {37,61} s308 := by
  apply Seed257Restricted.cut {37,61} 14 0xa227b8698a00f823288a08a2084a268a8202a2a2a000000 _ [s307,s248,s306] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h307,h248,h306⟩

theorem closed : ¬Seed257Restricted.possible {37,61} (32,[3,3,13,37,61],14) := h308
#print axioms closed
end Seven257Post31Both
