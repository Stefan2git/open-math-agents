import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s207 : S := (6758432,[3,127,191,1663,16381,131071,149503,253951,524287],108)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h207 : ¬Seed257Restricted.possible {37,61} s207 := by
  apply Seed257Restricted.cut {37,61} 11 0x3a0a73383ca00a3c0a238e0280e283a82a800ac0a8b02800e3b800 _ [] (by decide +kernel)
  simp

def s208 : S := (4657344,[1663,16381,131071,149503,253951,524287,4657343],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h208 : ¬Seed257Restricted.possible {37,61} s208 := by
  apply Seed257Restricted.cut {37,61} 14 0x3f0ce287360a69839e22888a1383887029a27339a673700f8d38329828c28800a698388288c38c38cc4 _ [] (by decide +kernel)
  simp

def s209 : S := (33548288,[3,127,191,1663,149503,4194271,16777183,32505727,33548287],136)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h209 : ¬Seed257Restricted.possible {37,61} s209 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e833e393330fe7c2a8000f838e7282a0a002aa00a2a2aa000000e2ca2828a2000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
