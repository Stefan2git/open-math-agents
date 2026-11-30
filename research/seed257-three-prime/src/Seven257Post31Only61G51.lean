import Seven257Restricted
import Seven257Post31Only61G44
import Seven257Post31Only61G48
import Seven257Post31Only61G49
import Seven257Post31Only61G50
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s153 : S := (8192,[3,13,127,1951,4831,6007],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h153 : ¬Seed257Restricted.possible {37,61} s153 := by
  apply Seed257Restricted.cut {37,61} 16 0xa8e383a0b2a8000a88a2a00038a228a21e79a24a6dee000000a9288a69a2c000aa44a60 _ [s147] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h147

def s154 : S := (6144,[13,127,1951,4831,6007,6143],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h154 : ¬Seed257Restricted.possible {37,61} s154 := by
  apply Seed257Restricted.cut {37,61} 12 0x2e72e038fa800a2e0a8284a8688a2c0000a2882a00a82a0a0a20288a02cf029da0a22828b2800a6028c38c90 _ [] (by decide +kernel)
  simp

def s155 : S := (4832,[3,13,127,751,1951,4831],41)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h155 : ¬Seed257Restricted.possible {37,61} s155 := by
  apply Seed257Restricted.cut {37,61} 17 0xe39832388833880a282888323888338828102db2e0f03838e63280a9a8802a2800a0a22c820482988800 _ [s146,s133,s145,s153,s152,s151,s154] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h146,h133,h145,h153,h152,h151,h154⟩

end Seven257Post31Only61
