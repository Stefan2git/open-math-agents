import Seven257Restricted
import Seven257Post31Only61G6
import Seven257Post31Only61G7
import Seven257Post31Only61G13
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s42 : S := (752,[13,127,383,487,607,751],43)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h42 : ¬Seed257Restricted.possible {37,61} s42 := by
  apply Seed257Restricted.cut {37,61} 18 0xa22282683b838e10a234a60a4ca030a3220a62882827828938ce1a25c3898dce608ca220e2082888039a00 _ [s22,s40,s41] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h22,h40,h41⟩

def s43 : S := (384,[13,19,61,47,127,383],31)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h43 : ¬Seed257Restricted.possible {37,61} s43 := by
  apply Seed257Restricted.cut {37,61} 21 0x28a1ca61e0a662820ce69828a0c2872898a0a08288838c28832330a0e20289c38e0a0288c380 _ [s19,s42] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h19,h42⟩

def s44 : S := (15584,[127,487,607,1123,1663,8191],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h44 : ¬Seed257Restricted.possible {37,61} s44 := by
  apply Seed257Restricted.cut {37,61} 13 0x298e2a0a1e40e3838e0e380692a690b04e32872887c0a4e3c293e302828827ca0980ce0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
