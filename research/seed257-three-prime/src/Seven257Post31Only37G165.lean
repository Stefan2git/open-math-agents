import Seven257Restricted
import Seven257Post31Only37G1
import Seven257Post31Only37G4
import Seven257Post31Only37G27
import Seven257Post31Only37G90
import Seven257Post31Only37G143
import Seven257Post31Only37G145
import Seven257Post31Only37G163
import Seven257Post31Only37G164
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s495 : S := (384,[3,3,31,73,103],17)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h495 : ¬Seed257Restricted.possible {37,61} s495 := by
  apply Seed257Restricted.cut {37,61} 16 0x28e92e20ca482888282882888286888a1a03a18a62828a000 _ [] (by decide +kernel)
  simp

def s496 : S := (74,[3,3,13,31,37],13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h496 : ¬Seed257Restricted.possible {37,61} s496 := by
  apply Seed257Restricted.cut {37,61} 21 0xa222238c88ce228288383883388880a80e2082800a23b8a828002a80aa0a2a30000a280a82a802a00 _ [s13,s3,s12] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h13,h3,h12⟩

def s497 : S := (72,[3,3,13,31,37],13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h497 : ¬Seed257Restricted.possible {37,61} s497 := by
  apply Seed257Restricted.cut {37,61} 22 0x38da5a698388a230f033a09888398c69380e2180038e0a0a21e5a40a82a8000 _ [s496,s82,s270,s495,s431,s437,s491,s494] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h496,h82,h270,h495,h431,h437,h491,h494⟩

end Seven257Post31Only37
