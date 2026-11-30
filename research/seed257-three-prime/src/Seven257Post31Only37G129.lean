import Seven257Restricted
import Seven257Post31Only37G126
import Seven257Post31Only37G128
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s387 : S := (196584,[3,103,3061,7933,8191,9343,131071],72)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h387 : ¬Seed257Restricted.possible {37,61} s387 := by
  apply Seed257Restricted.cut {37,61} 13 0x38a1fe380c0a26a69a03e80a6c000e3878e4a270a213ce3380e81a429a24e0e00a2e2888c010 _ [s384,s386] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h384,h386⟩

def s388 : S := (9344,[3,73,103,3061,7933,8191],48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h388 : ¬Seed257Restricted.possible {37,61} s388 := by
  apply Seed257Restricted.cut {37,61} 13 0xa69a60e092ca0a08f382839838388834e82220e2212a6380e81e80b23230a24a2636928a8880aa000a800 _ [s379] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h379

def s389 : S := (7934,[3,73,103,3061,7933],35)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h389 : ¬Seed257Restricted.possible {37,61} s389 := by
  apply Seed257Restricted.cut {37,61} 16 0xa226329c28a21f938d888ca221038a08a628830e938273a8e200ac0aa0280ac24000a669c2a00 _ [s388,s380,s387] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h388,h380,h387⟩

end Seven257Post31Only37
