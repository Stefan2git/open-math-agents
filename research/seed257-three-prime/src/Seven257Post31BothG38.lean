import Seven257Restricted
import Seven257Post31BothG35
import Seven257Post31BothG36
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s114 : S := (492488,[3,127,383,8191,131071,249727,492487],80)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h114 : ¬Seed257Restricted.possible {37,61} s114 := by
  apply Seed257Restricted.cut {37,61} 12 0x29e2738c8da824a00e272983ca60f98c38e74a0a34e828028c00 _ [] (by decide +kernel)
  simp

def s115 : S := (262112,[3,127,383,61561,131071,249727,262111],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h115 : ¬Seed257Restricted.possible {37,61} s115 := by
  apply Seed257Restricted.cut {37,61} 11 0x39a4f98328a0292988a0e3632828a0a0a200788c88f98828893300 _ [] (by decide +kernel)
  simp

def s116 : S := (249728,[3,127,383,1951,8191,61561,131071],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h116 : ¬Seed257Restricted.possible {37,61} s116 := by
  apply Seed257Restricted.cut {37,61} 16 0xa692a12e0a227282a20a80003ce0a20e0a783889e0838838c38c28802a80388e2388a200a800 _ [s107,s110,s109] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h107,h110,h109⟩

end Seven257Post31Both
