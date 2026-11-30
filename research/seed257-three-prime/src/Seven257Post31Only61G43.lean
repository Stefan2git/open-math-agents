import Seven257Restricted
import Seven257Post31Only61G42
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s129 : S := (2928,[13,127,151,751,2927],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h129 : ¬Seed257Restricted.possible {37,61} s129 := by
  apply Seed257Restricted.cut {37,61} 17 0xf3388a32828a002b802a0c6389a4282888230e63228830 _ [s128] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h128

def s130 : S := (190754,[13,127,751,1951,9661,49141],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h130 : ¬Seed257Restricted.possible {37,61} s130 := by
  apply Seed257Restricted.cut {37,61} 16 0x2a0a82a00b2a02a0a01e679c299a70a669c2c039f0a780a78280f828288078ca10a60e4a0e30da24 _ [] (by decide +kernel)
  simp

def s131 : S := (6152192,[13,127,1951,9661,1572511,4194271,6152191],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h131 : ¬Seed257Restricted.possible {37,61} s131 := by
  apply Seed257Restricted.cut {37,61} 14 0x2988a6929e00a2780e270e689a63203e20e369838ca1a03e0e1ca20c38a20e30e31ca20a0a2000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
