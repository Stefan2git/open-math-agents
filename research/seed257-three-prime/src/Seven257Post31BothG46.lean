import Seven257Restricted
import Seven257Post31BothG26
import Seven257Post31BothG34
import Seven257Post31BothG43
import Seven257Post31BothG44
import Seven257Post31BothG45
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s138 : S := (9398,[3,13,383,1951,8191,9397],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h138 : ¬Seed257Restricted.possible {37,61} s138 := by
  apply Seed257Restricted.cut {37,61} 16 0xe98c8c29a9280a2228824289f680e690a34a3839a0ca202a330a2231a43a43a1a428a1e4a6000b8e38000 _ [s132,s137,s136] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h132,h137,h136⟩

def s139 : S := (405782,[13,127,383,15607,28411,131071],61)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h139 : ¬Seed257Restricted.possible {37,61} s139 := by
  apply Seed257Restricted.cut {37,61} 14 0x3f39da680a2800a239de0a682880a22880a300a84a630ae0b82828c4a690e2a4a00289a429ca1c398c280 _ [] (by decide +kernel)
  simp

def s140 : S := (7104,[3,13,37,127,383,1951],33)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h140 : ¬Seed257Restricted.possible {37,61} s140 := by
  apply Seed257Restricted.cut {37,61} 27 0x388de23879833f29ce328699a4c292980ce072330a402fec000028f88c2828828c00 _ [s78,s79,s80,s103,s131,s138] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h78,h79,h80,h103,h131,h138⟩

end Seven257Post31Both
