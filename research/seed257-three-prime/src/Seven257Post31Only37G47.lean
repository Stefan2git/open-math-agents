import Seven257Restricted
import Seven257Post31Only37G46
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s141 : S := (4584,[3,31,73,191,3301],28)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h141 : ¬Seed257Restricted.possible {37,61} s141 := by
  apply Seed257Restricted.cut {37,61} 16 0xa7a0f26320c29e80f8c0a24e628869929d380a0a2220e40e82868929c29ca0283288880e0e382a80280 _ [s139] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h139

def s142 : S := (149504,[191,8191,52813,95203,131071,149503],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h142 : ¬Seed257Restricted.possible {37,61} s142 := by
  apply Seed257Restricted.cut {37,61} 14 0x298a638c78de3303ce803a3280a3282ca01a833828878e0e0a40a33873a00c298e0e0384 _ [] (by decide +kernel)
  simp

def s143 : S := (20280192,[3,73,191,3967,16381,52813,4194271,16777183],99)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h143 : ¬Seed257Restricted.possible {37,61} s143 := by
  apply Seed257Restricted.cut {37,61} 10 0x29e0a1a688c0f2a00f2a03a00a32883ca2a80028eb003e0a2ac00a2a8000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
