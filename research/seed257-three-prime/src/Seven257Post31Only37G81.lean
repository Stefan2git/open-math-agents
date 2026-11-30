import Seven257Restricted
import Seven257Post31Only37G57
import Seven257Post31Only37G80
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s243 : S := (195072,[3,31,127,191,1663,16381,131071,149503],76)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h243 : ¬Seed257Restricted.possible {37,61} s243 := by
  apply Seed257Restricted.cut {37,61} 16 0xbe70a03f0b4bce2833e0398a28a8002a0aa0003ba228a0a8000000 _ [s242,s241,s240] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h242,h241,h240⟩

def s244 : S := (131072,[3,31,73,127,191,1663,16381],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h244 : ¬Seed257Restricted.possible {37,61} s244 := by
  apply Seed257Restricted.cut {37,61} 14 0xe82878e0a21a432888832b80a48e324a0e63820e982898c28288a080a222a80b0a82800eca88000 _ [s171] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h171

def s245 : S := (131072,[73,127,191,1663,16381,95231,131071],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h245 : ¬Seed257Restricted.possible {37,61} s245 := by
  apply Seed257Restricted.cut {37,61} 12 0x3b0e80a328a0284a7a0a280392e80a280a283a00b2828c1a2288284a00f30 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
