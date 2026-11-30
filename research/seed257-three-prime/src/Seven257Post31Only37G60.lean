import Seven257Restricted
import Seven257Post31Only37G57
import Seven257Post31Only37G59
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s180 : S := (393144,[73,1663,131071,253951,388111,393143],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h180 : ¬Seed257Restricted.possible {37,61} s180 := by
  apply Seed257Restricted.cut {37,61} 14 0xe3286e380b3cc8ce60b283840a342898e31c3e78288290e7230a8298a48288839c8ca00e381a824280 _ [s179] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h179

def s181 : S := (253952,[3,73,127,191,1663,16381,131071,253951],78)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h181 : ¬Seed257Restricted.possible {37,61} s181 := by
  apply Seed257Restricted.cut {37,61} 14 0xa23288ce02a0689038a038e31ca60e30a00f8c3c388a0c2838c83e38288e0a300aa00a8a2802a000 _ [s172,s178,s180] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h172,h178,h180⟩

def s182 : S := (24374928,[3,31,16381,131071,485593,776221,1048573],92)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h182 : ¬Seed257Restricted.possible {37,61} s182 := by
  apply Seed257Restricted.cut {37,61} 16 0x3a780ce37aa078c8aa00a8a82a043a21038a4ca61e379c0388a0e281e80a82a000ee02b002998a6328a0e000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
