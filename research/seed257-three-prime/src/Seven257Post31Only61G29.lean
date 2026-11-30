import Seven257Restricted
import Seven257Post31Only61G28
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s87 : S := (6152192,[61,1663,19423,131071,388111,524287,1048447,6152191],124)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h87 : ¬Seed257Restricted.possible {37,61} s87 := by
  apply Seed257Restricted.cut {37,61} 13 0xa739ca03928982987e1a48a21a62872834e6329288878de234a7838c292888700288e30b0b2800 _ [s86] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h86

def s88 : S := (4194272,[61,751,1663,19423,388111,524287,1048447,4194271],116)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h88 : ¬Seed257Restricted.possible {37,61} s88 := by
  apply Seed257Restricted.cut {37,61} 14 0x388e0ca221f28832cce28428a0a63384fc28a0e4a628280398a20f02893f280a80a4038a2800 _ [] (by decide +kernel)
  simp

def s89 : S := (1048448,[61,751,1663,19423,131071,388111,524287,1048447],111)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h89 : ¬Seed257Restricted.possible {37,61} s89 := by
  apply Seed257Restricted.cut {37,61} 16 0x38e31a4e237e1cca38c03e780f80b8280393e0f838c1a828284ca22370692d83a000 _ [s87,s88] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h87,h88⟩

end Seven257Post31Only61
