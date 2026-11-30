import Seven257Restricted
import Seven257Post31Only61G1
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s6 : S := (6152192,[127,1213,1663,24481,131071,499423,524287,2096893,6152191],137)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h6 : ¬Seed257Restricted.possible {37,61} s6 := by
  apply Seed257Restricted.cut {37,61} 13 0xe287393f30e4e2328903df828a882a000a7ff28003ce4f8c3d39c3dca6043a4a100 _ [s5] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h5

def s7 : S := (2096894,[127,751,1213,1663,24481,131071,499423,524287,2096893],124)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h7 : ¬Seed257Restricted.possible {37,61} s7 := by
  apply Seed257Restricted.cut {37,61} 12 0xa637e0e22884a78289a5ce0a200fa1c38a18a0e303c28800 _ [s6] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h6

def s8 : S := (1048448,[127,751,1213,1663,24481,131071,499423,524287,1048447],123)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h8 : ¬Seed257Restricted.possible {37,61} s8 := by
  apply Seed257Restricted.cut {37,61} 13 0x3e81b5e6398a06d2893cfc4fc691a23384c290f9c2c728e381a85e30e3039cca0a2330a0e1a2328000 _ [s3,s7] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h3,h7⟩

end Seven257Post31Only61
