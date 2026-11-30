import Seven257Restricted
import Seven257Post31Only61G136
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s411 : S := (23982272,[61,47,103,6143,16381,154591,4194271],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h411 : ¬Seed257Restricted.possible {37,61} s411 := by
  apply Seed257Restricted.cut {37,61} 11 0x3e4e61a0a67a4e1a038ca1e0e300b23f0e830bc3838c00a2339a4a618a20a230a2338038e8338288ca2000 _ [] (by decide +kernel)
  simp

def s412 : S := (3079628,[61,47,103,6143,16381,131071,154591],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h412 : ¬Seed257Restricted.possible {37,61} s412 := by
  apply Seed257Restricted.cut {37,61} 13 0xa689c8a24c8e382038e9a329802a0a6280b638c2a02a0a20398b0e0b230000a23738ce0e028aa8000 _ [s411] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h411

def s413 : S := (154592,[61,47,103,4831,6143,16381,131071],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h413 : ¬Seed257Restricted.possible {37,61} s413 := by
  apply Seed257Restricted.cut {37,61} 13 0x39a983e0ca0e303888a228038cccb2280a2207ca982a10e2862880a282840e6b8c4a838c63cc0a28280800 _ [s408,s410] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h408,h410⟩

end Seven257Post31Only61
