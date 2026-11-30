import Seven257Restricted
import Seven257Post31Only37G105
import Seven257Post31Only37G107
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s324 : S := (210944,[73,103,8191,12241,49141,63487,131071],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h324 : ¬Seed257Restricted.possible {37,61} s324 := by
  apply Seed257Restricted.cut {37,61} 15 0xf298c288dc298ccc788e18e9a0c38890a68293980e203a7828f880e22340a6272980a273830e32838c33000 _ [s322,s321,s323] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h322,h321,h323⟩

def s325 : S := (131072,[73,103,8191,12241,49141,63487],67)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h325 : ¬Seed257Restricted.possible {37,61} s325 := by
  apply Seed257Restricted.cut {37,61} 13 0x28e33c38e0e0c028a87382980a286d33c38c228880e328282882300 _ [s315,s316] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h315,h316⟩

def s326 : S := (1048574,[73,103,49141,63487,97927,524287,1048447],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h326 : ¬Seed257Restricted.possible {37,61} s326 := by
  apply Seed257Restricted.cut {37,61} 16 0x2a0a23ca00f829ca22833830a269e9232813a843a4a002a1e7b6980e2838000ce0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
