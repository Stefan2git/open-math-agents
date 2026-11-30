import Seven257Restricted
import Seven257Post31Only61G0
import Seven257Post31Only61G2
import Seven257Post31Only61G3
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s12 : S := (4194272,[751,1663,8191,24481,308101,499423,4194271],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h12 : ¬Seed257Restricted.possible {37,61} s12 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a0e270e23e203c2ca068cb290e3283e883938029cca3802890a3800a7838a300 _ [] (by decide +kernel)
  simp

def s13 : S := (308102,[127,751,1213,1663,8191,15607,24481,131071],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h13 : ¬Seed257Restricted.possible {37,61} s13 := by
  apply Seed257Restricted.cut {37,61} 15 0x38a0e30a23838a01f3c1e3884e828873e6280e81a43dde30128de3840e3820e78287928ca30f038e03820 _ [s2,s8] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h2,h8⟩

def s14 : S := (190754,[127,751,1213,1663,8191,15607,24481,131071],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h14 : ¬Seed257Restricted.possible {37,61} s14 := by
  apply Seed257Restricted.cut {37,61} 19 0x39e5f8e31e0e372998288029a60a263328288068a0a10a228628038e4e33870e4cde60a20a20a230e20800 _ [s13,s10,s11,s12] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h13,h10,h11,h12⟩

end Seven257Post31Only61
