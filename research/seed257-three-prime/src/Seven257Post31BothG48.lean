import Seven257Restricted
import Seven257Post31BothG47
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s144 : S := (15608,[13,37,127,383,1951,6143],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h144 : ¬Seed257Restricted.possible {37,61} s144 := by
  apply Seed257Restricted.cut {37,61} 19 0xe7293829e0e0b838dc39828838a780b0a203e4ce080a4a24a260e0388e2028a0a00a220 _ [s143] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h143

def s145 : S := (98048,[127,383,1951,6143,15391],49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h145 : ¬Seed257Restricted.possible {37,61} s145 := by
  apply Seed257Restricted.cut {37,61} 21 0x39e88a13e30ce1a2284a0293380a639838c70a63380e6c0f309cce20 _ [] (by decide +kernel)
  simp

def s146 : S := (15392,[13,37,127,383,1951,6143],44)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h146 : ¬Seed257Restricted.possible {37,61} s146 := by
  apply Seed257Restricted.cut {37,61} 16 0xe227889e0e6638e1e2203889e020e89698cca203c28832e0c8c0e0398a204 _ [s144] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h144

end Seven257Post31Both
