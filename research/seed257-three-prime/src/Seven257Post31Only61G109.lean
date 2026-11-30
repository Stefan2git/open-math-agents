import Seven257Restricted
import Seven257Post31Only61G108
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s327 : S := (131072,[61,103,607,6007,12241,16381,131071],75)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h327 : ¬Seed257Restricted.possible {37,61} s327 := by
  apply Seed257Restricted.cut {37,61} 15 0x3ca20ba02a02a0a01a792329e28384e70a628228831c38e2a2012880e2230e279281 _ [] (by decide +kernel)
  simp

def s328 : S := (16382,[61,103,607,6007,12241,16381],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h328 : ¬Seed257Restricted.possible {37,61} s328 := by
  apply Seed257Restricted.cut {37,61} 14 0x298ca4ea30b138a0a1a60a780a78280e2a0a0068980e233a0d33288800 _ [s326,s327] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h326,h327⟩

def s329 : S := (12242,[61,103,607,6007,6121,8191],56)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h329 : ¬Seed257Restricted.possible {37,61} s329 := by
  apply Seed257Restricted.cut {37,61} 14 0x38c8a219e72838c8289ca08e2028883882888780e79a608e3298d33802c8e373389028898a1a242828c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
