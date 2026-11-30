import Seven257Restricted
import Seven257Post31Only61G27
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s84 : S := (31981568,[61,751,1663,8191,19423,388111,1048573,4194271],110)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h84 : ¬Seed257Restricted.possible {37,61} s84 := by
  apply Seed257Restricted.cut {37,61} 12 0xa8338a7a00a84fa3c02a13e8f00a84e838a20000ba6980e34288e12a0e3384e0dc398a3a000 _ [s83] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h83

def s85 : S := (1048574,[61,751,1663,8191,19423,131071,388111,1048573],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h85 : ¬Seed257Restricted.possible {37,61} s85 := by
  apply Seed257Restricted.cut {37,61} 14 0xe788ca129f80e680a4e200a7f8ca00e287883c0a24e260a61a238a202a02a0a04b2a0692800 _ [s84] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h84

def s86 : S := (31981568,[61,1663,19423,131071,388111,1048447,6152191,16777183],129)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h86 : ¬Seed257Restricted.possible {37,61} s86 := by
  apply Seed257Restricted.cut {37,61} 12 0x3e60e37dc0e34f83298ca02883887890e333838cc398e30a3290e32d28078ce1ce0d38c89828898a00a638c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
