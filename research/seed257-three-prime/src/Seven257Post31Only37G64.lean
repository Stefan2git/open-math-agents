import Seven257Restricted
import Seven257Post31Only37G63
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s192 : S := (253952,[3,127,191,16381,131071,242797,253951],79)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h192 : ¬Seed257Restricted.possible {37,61} s192 := by
  apply Seed257Restricted.cut {37,61} 16 0x39e298288c2a00f8828e281e38ca0a00a698a1f30299ce0e333338288e0029000 _ [s191,s190] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h191,h190⟩

def s193 : S := (3405824,[127,1663,16381,131071,223087,253951,786431,1048573],120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h193 : ¬Seed257Restricted.possible {37,61} s193 := by
  apply Seed257Restricted.cut {37,61} 14 0x38e383cce07e17929e9f00e383a0a0a200e32cce03a201e64f9e03f80a2284cca20038e0f10a276923880 _ [] (by decide +kernel)
  simp

def s194 : S := (780288,[1663,16381,131071,223087,253951,524287,780287],112)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h194 : ¬Seed257Restricted.possible {37,61} s194 := by
  apply Seed257Restricted.cut {37,61} 15 0x388dce1e83873387ca73384e63923938c3f80a2284ca0a200288a0a212880e4 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
