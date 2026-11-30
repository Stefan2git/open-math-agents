import Seven257Restricted
import Seven257Post31Only37G70
import Seven257Post31Only37G73
import Seven257Post31Only37G74
import Seven257Post31Only37G75
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s228 : S := (137437872128,[3,127,191,1663,16381,149503,4194271,8126431,16777183,2147483647],154)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h228 : ¬Seed257Restricted.possible {37,61} s228 := by
  apply Seed257Restricted.cut {37,61} 18 0x38b0b0a2829cba02a00a282a80a80aac0a2aaaa000002aa03aaac0000000 _ [] (by decide +kernel)
  simp

def s229 : S := (16777184,[3,127,191,1663,16381,149503,4194271,8126431,16777183],123)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h229 : ¬Seed257Restricted.possible {37,61} s229 := by
  apply Seed257Restricted.cut {37,61} 18 0x3cf281ea02a0a3038c288878f90e38a0400e9a7eca10faa002aaaaa800000000 _ [s228,s227] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h228,h227⟩

def s230 : S := (6758432,[3,127,191,1663,16381,149503,253951,524287,4194271],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h230 : ¬Seed257Restricted.possible {37,61} s230 := by
  apply Seed257Restricted.cut {37,61} 18 0xe9a273223a828039e27a4cce2a0a003a8438ac2a00000029a4a7e380a4f28029e0f2838000 _ [s212,s224,s220,s223,s229] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h212,h224,h220,h223,h229⟩

end Seven257Post31Only37
