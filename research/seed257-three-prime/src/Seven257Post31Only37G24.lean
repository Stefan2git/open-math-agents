import Seven257Restricted
import Seven257Post31Only37G21
import Seven257Post31Only37G23
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s72 : S := (11888,[127,743,1663,6121,8191,9343],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h72 : ¬Seed257Restricted.possible {37,61} s72 := by
  apply Seed257Restricted.cut {37,61} 16 0xe3288c798ce303c288da2379e63338c28029a4c34f282288300e0 _ [s69] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h69

def s73 : S := (8192,[73,127,743,1663,6121,8191],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h73 : ¬Seed257Restricted.possible {37,61} s73 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e0e0e3828380e380a20a228a02c380a0f2038884a224e7982923828898e230f028e10a262980a200 _ [s63,s65,s72,s71] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h63,h65,h72,h71⟩

def s74 : S := (74168,[1663,2971,3061,8191,74167],59)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h74 : ¬Seed257Restricted.possible {37,61} s74 := by
  apply Seed257Restricted.cut {37,61} 15 0x38e281da63327a4e0ca6228318289dca204e2738cd829e60a40e983e0e03830a32832288820e3320 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
