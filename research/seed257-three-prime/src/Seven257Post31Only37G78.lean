import Seven257Restricted
import Seven257Post31Only37G77
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s234 : S := (2147483648,[3,127,191,16381,131071,149503,524287,3405823,260045791],129)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h234 : ¬Seed257Restricted.possible {37,61} s234 := by
  apply Seed257Restricted.cut {37,61} 14 0x2f28269829838882888fa20c02be0ce70a30a0a20e2a8200e2a0000 _ [] (by decide +kernel)
  simp

def s235 : S := (260045792,[3,127,191,16381,131071,149503,524287,3405823,260045791],129)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h235 : ¬Seed257Restricted.possible {37,61} s235 := by
  apply Seed257Restricted.cut {37,61} 15 0x29ca0e39298a221cf2a4a3a4a0e300ec0038d8e689e839f029289f1f70e36900e7f39380b800000 _ [s234,s233] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h234,h233⟩

def s236 : S := (8126432,[3,127,191,16381,131071,149503,524287,3405823,8126431],124)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h236 : ¬Seed257Restricted.possible {37,61} s236 := by
  apply Seed257Restricted.cut {37,61} 14 0xa268df0e7cc29cca600e92923a260289fe2700e3cc2f3040e790a6933b003a1a6ebaa000000 _ [s235] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h235

end Seven257Post31Only37
