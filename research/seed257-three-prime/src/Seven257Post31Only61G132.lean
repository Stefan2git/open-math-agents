import Seven257Restricted
import Seven257Post31Only61G131
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s396 : S := (1572512,[61,47,103,4831,131071,262111,524287,1572511],101)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h396 : ¬Seed257Restricted.possible {37,61} s396 := by
  apply Seed257Restricted.cut {37,61} 11 0xe63a0a038a306ba62ce0a7800e728a038e8003a6380e82c280e82a038380a233e2880ac0038a800 _ [s395] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h395

def s397 : S := (54001664,[47,4831,49141,131071,262111,1048573,7995391,54001663],133)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h397 : ¬Seed257Restricted.possible {37,61} s397 := by
  apply Seed257Restricted.cut {37,61} 17 0x38a1cfe39038c8cccc28e33c1b2c1fe2380ca6728900e392833390e038ce138ce1e37028d30 _ [] (by decide +kernel)
  simp

def s398 : S := (1048574,[61,47,103,4831,49141,131071,262111,1048573],97)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h398 : ¬Seed257Restricted.possible {37,61} s398 := by
  apply Seed257Restricted.cut {37,61} 12 0xe33838c79e88c2988ca04e3790a2b80438ce0e31cf839c383628898a0029a3a04ea28000 _ [s397] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h397

end Seven257Post31Only61
