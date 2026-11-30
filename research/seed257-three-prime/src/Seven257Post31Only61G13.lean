import Seven257Restricted
import Seven257Post31Only61G9
import Seven257Post31Only61G10
import Seven257Post31Only61G12
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s39 : S := (6008,[13,127,487,607,751,3061],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h39 : ¬Seed257Restricted.possible {37,61} s39 := by
  apply Seed257Restricted.cut {37,61} 15 0x38e789de7803ce0a20e0e23838380d00398c9a23982c28ca00a23384a2328834a702880e23820 _ [s28,s32,s31,s36] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h28,h32,h31,h36⟩

def s40 : S := (3062,[13,127,487,607,751,3061],46)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h40 : ¬Seed257Restricted.possible {37,61} s40 := by
  apply Seed257Restricted.cut {37,61} 17 0xe2268a6208a0a2370c8ca1e26320289a780a20f9293238398ca882c0a0f202a2028843800 _ [s39,s37,s38] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h39,h37,h38⟩

def s41 : S := (6008,[383,487,751,1213,3301],45)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h41 : ¬Seed257Restricted.possible {37,61} s41 := by
  apply Seed257Restricted.cut {37,61} 18 0x2a80a23384a4e628c2c0a24a3a690ce038dc388ca0382887888c7e22232876d802a12938880a0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
