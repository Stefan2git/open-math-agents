import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s186 : S := (65011448,[3,16381,242797,388111,524287,33554167,65011447],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h186 : ¬Seed257Restricted.possible {37,61} s186 := by
  apply Seed257Restricted.cut {37,61} 11 0x2a08b82288a08c0e0fe0a0ce9829380398a698a0a0e28828003ce1a4a61aa0a040 _ [] (by decide +kernel)
  simp

def s187 : S := (33548288,[3,242797,388111,524287,4194271,8126431,33548287],123)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h187 : ¬Seed257Restricted.possible {37,61} s187 := by
  apply Seed257Restricted.cut {37,61} 14 0x298a32cb30e7803ee280f98a02a000bae000a884298a0a0a200 _ [] (by decide +kernel)
  simp

def s188 : S := (8126432,[3,16381,242797,253951,388111,524287,4194271],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h188 : ¬Seed257Restricted.possible {37,61} s188 := by
  apply Seed257Restricted.cut {37,61} 14 0x39e60cb0a8a0a2283028a4290e6280f9c3ce03a4e93332888c4f0e930aa128288038ce0a23800 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
