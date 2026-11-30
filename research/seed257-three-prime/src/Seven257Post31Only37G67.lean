import Seven257Restricted
import Seven257Post31Only37G60
import Seven257Post31Only37G61
import Seven257Post31Only37G64
import Seven257Post31Only37G65
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s201 : S := (195072,[3,31,73,127,191,1663,16381,131071],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h201 : ¬Seed257Restricted.possible {37,61} s201 := by
  apply Seed257Restricted.cut {37,61} 13 0x3b2938c0fcdcc3ce230a2802903e2ac0a8003888eae002a802aa00aa0000e23a20a22aa008000 _ [s181,s183,s192,s197] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h181,h183,h192,h197⟩

def s202 : S := (3405824,[3,31,1663,16381,131071,149503,1048573,3104887],103)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h202 : ¬Seed257Restricted.possible {37,61} s202 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a620eaa002dc388f838838aa806a810a80aa1c28000f288a12aa000a78d2828a0288a00 _ [] (by decide +kernel)
  simp

def s203 : S := (3047424,[3,31,1663,16381,131071,149503,388111,1048573],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h203 : ¬Seed257Restricted.possible {37,61} s203 := by
  apply Seed257Restricted.cut {37,61} 18 0xfa78ce373e328ca207a00e372a0a8000eaa00038aa02a00038ca1cce92ac000a696a8038a028a00 _ [s202] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h202

end Seven257Post31Only37
