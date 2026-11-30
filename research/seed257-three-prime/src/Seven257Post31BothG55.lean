import Seven257Restricted
import Seven257Post31BothG54
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s165 : S := (4811648,[3,61,1663,37591,262111,524287,1568767,4194271],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h165 : ¬Seed257Restricted.possible {37,61} s165 := by
  apply Seed257Restricted.cut {37,61} 18 0xf3393e4cc38c38e4ca7929a4a6038830f39838dccce0e30c870e630a200a238388a2a02c00 _ [s163] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h163

def s166 : S := (4194272,[3,61,1663,37591,262111,524287,1568767,4194271],109)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h166 : ¬Seed257Restricted.possible {37,61} s166 := by
  apply Seed257Restricted.cut {37,61} 15 0x29a4fe0298a78e62800ce0e029a4ba304ac0a9280a230a82c28a028000 _ [s165,s164] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h165,h164⟩

def s167 : S := (4811648,[3,61,131071,262111,524287,1568767,3405823,4811647],122)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h167 : ¬Seed257Restricted.possible {37,61} s167 := by
  apply Seed257Restricted.cut {37,61} 13 0x2de3ea21038e98038a69e8c003c28f89838ce00e7c1ea0a810e80e82800 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
