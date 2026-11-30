import Seven257Restricted
import Seven257Post31Only37G117
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s354 : S := (16252862,[73,6143,12241,13183,131071,524287,2096893,8126431],122)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h354 : ¬Seed257Restricted.possible {37,61} s354 := by
  apply Seed257Restricted.cut {37,61} 13 0xe8a31f870a4cca674e00e328873878288dcc388e0288e0a0288e0e0e200 _ [s353] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h353

def s355 : S := (1566848,[73,6143,12241,13183,131071,253951,524287,1048447],116)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h355 : ¬Seed257Restricted.possible {37,61} s355 := by
  apply Seed257Restricted.cut {37,61} 16 0xa8699a224e03e730e230e3383803b28a079a0e7dd829e60e20398cce0e0a2000a23828a028a04288ca20c90 _ [s354] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h354

def s356 : S := (507902,[73,6143,8191,12241,13183,131071,253951],90)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h356 : ¬Seed257Restricted.possible {37,61} s356 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a4ca2730fccca63029e80e2280e6328380029e732878ce1ca00f3838ce038e04a23820a4a600a633830 _ [s352,s355] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h352,h355⟩

end Seven257Post31Only37
