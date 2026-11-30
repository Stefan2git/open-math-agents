import Seven257Restricted
import Seven257Post31BothG77
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s234 : S := (1048448,[3,311,37591,131071,499711,524287,1048447],96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h234 : ¬Seed257Restricted.possible {37,61} s234 := by
  apply Seed257Restricted.cut {37,61} 15 0xb3329bcc38ce42a84e4aa0293a4e0e728382800e93f000a9a3880acc4a2788e380a81aa200000 _ [s233] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h233

def s235 : S := (499712,[3,311,8191,37591,131071,499711],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h235 : ¬Seed257Restricted.possible {37,61} s235 := by
  apply Seed257Restricted.cut {37,61} 19 0xe7899e26980eda692a5a78e129a842900f62829b4e4e60a28002a72039a438a06900e272388e0a08c0 _ [s234] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h234

def s236 : S := (131072,[3,61,311,8191,37591,131071],57)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h236 : ¬Seed257Restricted.possible {37,61} s236 := by
  apply Seed257Restricted.cut {37,61} 17 0x29f4a938c0a69cb38c0a2788a438a8a0a020a2290a22030e728386988298a1cf38c0e33833838790a602c000 _ [s232,s235] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h232,h235⟩

end Seven257Post31Both
