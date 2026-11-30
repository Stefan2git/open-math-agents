import Seven257Restricted
import Seven257Post31Only61G44
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s135 : S := (109051904,[13,127,1951,24571,154591,1048447,1048573,6152191],112)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h135 : ¬Seed257Restricted.possible {37,61} s135 := by
  apply Seed257Restricted.cut {37,61} 13 0x2ce4f88c38ce2843e3800f393a78330f33288a10f8f002f00e93e80e42a02939ca00a2738c2c0 _ [] (by decide +kernel)
  simp

def s136 : S := (109038488,[13,127,1951,24571,154591,1048447,1048573,6152191],112)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h136 : ¬Seed257Restricted.possible {37,61} s136 := by
  apply Seed257Restricted.cut {37,61} 15 0x389e287f70ce0ce20ca00e9398323e280f70e78d38cc3280ca243a2283689000 _ [s135,s134] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h135,h134⟩

def s137 : S := (6152192,[13,127,751,1951,24571,154591,1048447,1048573],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h137 : ¬Seed257Restricted.possible {37,61} s137 := by
  apply Seed257Restricted.cut {37,61} 12 0x2a0e280a27880a288298a720a638038de38c029f838ce33800a684b282882800a6ca00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
