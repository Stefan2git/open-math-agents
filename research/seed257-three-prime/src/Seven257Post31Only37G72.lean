import Seven257Restricted
import Seven257Post31Only37G71
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s216 : S := (65011448,[3,127,191,1663,16381,149503,524287,33554167,65011447],124)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h216 : ¬Seed257Restricted.possible {37,61} s216 := by
  apply Seed257Restricted.cut {37,61} 12 0x3f838d8e30e800e93282883b0a0a200f8c39f0a0a213888e32880e37223cca20010 _ [s215,s214] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h215,h214⟩

def s217 : S := (54493184,[3,127,191,16381,149503,524287,8126431,33554167,54493183],136)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h217 : ¬Seed257Restricted.possible {37,61} s217 := by
  apply Seed257Restricted.cut {37,61} 15 0x3898e726298ce0e1a0a1e40e82828c7a2789f329f28360f223800299ebc000e67298eaac002ac0000 _ [] (by decide +kernel)
  simp

def s218 : S := (33554168,[3,127,191,1663,16381,149503,524287,4194271,8126431],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h218 : ¬Seed257Restricted.possible {37,61} s218 := by
  apply Seed257Restricted.cut {37,61} 12 0x3a0f388c3ce230e6a8038cec2e8002a0a68b002898a8280aa00ab0a2800e88282e80000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
