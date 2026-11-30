import Seven257Restricted
import Seven257Post31Only61G14
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s45 : S := (1214,[13,127,487,1123,1213],36)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h45 : ¬Seed257Restricted.possible {37,61} s45 := by
  apply Seed257Restricted.cut {37,61} 19 0x2a08a8293872288638e224e60b8e66082ca7930a38b380298ca0a2129280e6280ca228a08028a028cc04 _ [] (by decide +kernel)
  simp

def s46 : S := (282,[13,19,61,127,281],25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h46 : ¬Seed257Restricted.possible {37,61} s46 := by
  apply Seed257Restricted.cut {37,61} 19 0x2dba25280ee0a88028a6a4a00b28a00e33c38a128a380e280c28cc900c2868980e3268280e0a32828820 _ [s44,s45] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h44,h45⟩

def s47 : S := (4194272,[13,127,751,1994623,3714943,4194271],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h47 : ¬Seed257Restricted.possible {37,61} s47 := by
  apply Seed257Restricted.cut {37,61} 10 0x38a2782988a00a838c28c0b898a6302ce0e20288a0e0a206a0e33380e300 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
