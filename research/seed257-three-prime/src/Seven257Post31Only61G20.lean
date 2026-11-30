import Seven257Restricted
import Seven257Post31Only61G19
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s60 : S := (499712,[61,751,1663,8191,155383,388111],71)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h60 : ¬Seed257Restricted.possible {37,61} s60 := by
  apply Seed257Restricted.cut {37,61} 21 0x2ce7c8c388e33222230a43e0a4a200f8ca0e0a200a830a882a0302e0c980a220 _ [s57,s59] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h57,h59⟩

def s61 : S := (1048574,[61,127,191,751,1663,155383,262111,1048573],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h61 : ¬Seed257Restricted.possible {37,61} s61 := by
  apply Seed257Restricted.cut {37,61} 11 0x3df8de0fa02a003a0ac03988a0b280a2283a2800b3a0069a82a80692a000 _ [] (by decide +kernel)
  simp

def s62 : S := (388112,[61,127,191,751,1663,155383,262111],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h62 : ¬Seed257Restricted.possible {37,61} s62 := by
  apply Seed257Restricted.cut {37,61} 18 0xe3c38e18ae8a30088dcca04a8690a63fe03e02237ccdc28938a012a221f40a700 _ [s61] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h61

end Seven257Post31Only61
