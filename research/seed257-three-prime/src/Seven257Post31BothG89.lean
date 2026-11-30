import Seven257Restricted
import Seven257Post31BothG88
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s267 : S := (786432,[3,37,61,823,8191,24571,131071,524287],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h267 : ¬Seed257Restricted.possible {37,61} s267 := by
  apply Seed257Restricted.cut {37,61} 15 0xa628a23aa02a002aa0800aa80a800aa0a0aa02c02a2288002ac2c2ca002e0a00 _ [s265] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h265

def s268 : S := (7995392,[3,37,524287,786271,1685503,2096893,4194271,7995391],128)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h268 : ¬Seed257Restricted.possible {37,61} s268 := by
  apply Seed257Restricted.cut {37,61} 19 0x3a7983e0e3039233aac0aa000e6a810e3e298e20a230e228382880e098a22288882a001289aa042a84a000 _ [] (by decide +kernel)
  simp

def s269 : S := (1685504,[3,37,61,131071,524287,786271,1048447,1685503],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h269 : ¬Seed257Restricted.possible {37,61} s269 := by
  apply Seed257Restricted.cut {37,61} 15 0xb83a4a70a230388ce2038c33888282873e8288288388ce3300a228a02c00e3a882800 _ [s268] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h268

end Seven257Post31Both
