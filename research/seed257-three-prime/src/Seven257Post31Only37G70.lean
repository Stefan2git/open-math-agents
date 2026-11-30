import Seven257Restricted
import Seven257Post31Only37G69
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s210 : S := (32505728,[3,127,191,1663,16381,149503,253951,4194271,16777183],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h210 : ¬Seed257Restricted.possible {37,61} s210 := by
  apply Seed257Restricted.cut {37,61} 11 0x38b28a82c0a83a28000aa2a000aaa0aa00a8282a280002aa82a0000 _ [] (by decide +kernel)
  simp

def s211 : S := (12189648,[3,127,191,1663,16381,149503,253951,524287,4194271],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h211 : ¬Seed257Restricted.possible {37,61} s211 := by
  apply Seed257Restricted.cut {37,61} 15 0x28e2892280a230e28b2a80aa0a800aa02c2a28a00002aec3b00002a80b0ab02b00a8282a80b000 _ [s210,s209] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h210,h209⟩

def s212 : S := (9388032,[3,127,191,1663,16381,149503,253951,524287,4194271],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h212 : ¬Seed257Restricted.possible {37,61} s212 := by
  apply Seed257Restricted.cut {37,61} 11 0xa27e27380289e60a20f89ce00e28e038c8a22c0028e0e32c0e80b2a03a000 _ [s211] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h211

end Seven257Post31Only37
