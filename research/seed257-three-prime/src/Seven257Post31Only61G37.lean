import Seven257Restricted
import Seven257Post31Only61G14
import Seven257Post31Only61G15
import Seven257Post31Only61G16
import Seven257Post31Only61G35
import Seven257Post31Only61G36
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s111 : S := (488,[13,19,47,127,191,487],33)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h111 : ¬Seed257Restricted.possible {37,61} s111 := by
  apply Seed257Restricted.cut {37,61} 16 0x2a689229a70e28a30800e2b003ea070cee221a48a3629c028a34a4a6232a90001ea28040 _ [s110,s108,s107,s109] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h110,h108,h107,h109⟩

def s112 : S := (192,[3,13,19,61,47,127],24)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h112 : ¬Seed257Restricted.possible {37,61} s112 := by
  apply Seed257Restricted.cut {37,61} 12 0xe2283288d0e23880a268388838868888a00a280a2828381a68338882888a22ca02a02a0a00a23a0a0a20000 _ [s43,s46,s48] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h43,h46,h48⟩

def s113 : S := (262112,[47,1663,6091,9661,131071,249727,262111],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h113 : ¬Seed257Restricted.possible {37,61} s113 := by
  apply Seed257Restricted.cut {37,61} 11 0x3a4a4cccca28e078d38a0e1c398de2320288a1ce1f9298ca080a00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
