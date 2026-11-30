import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s231 : S := (32505728,[3,127,191,16381,131071,149503,3405823,16777183,32505727],131)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h231 : ¬Seed257Restricted.possible {37,61} s231 := by
  apply Seed257Restricted.cut {37,61} 14 0x3cff2803aa003f33238cce38c2a8038ce0e3399e038aa000ecb00000 _ [] (by decide +kernel)
  simp

def s232 : S := (12189648,[3,127,191,16381,131071,149503,253951,524287,3405823],119)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h232 : ¬Seed257Restricted.possible {37,61} s232 := by
  apply Seed257Restricted.cut {37,61} 15 0xa32338aa04e9cce3838e680e2b0028b28003fa82c2e8a00aa000003cfe02aa8000a2b0ab0000 _ [s231] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h231

def s233 : S := (2615672064,[3,127,191,16381,131071,149503,524287,3405823,260045791,2147483647],160)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h233 : ¬Seed257Restricted.possible {37,61} s233 := by
  apply Seed257Restricted.cut {37,61} 16 0x38a09e2827e4e4e334a3688d398e69ca7e3690299e0e7280039cf8c000a286a0b083a80a80cfa8a00a80000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
