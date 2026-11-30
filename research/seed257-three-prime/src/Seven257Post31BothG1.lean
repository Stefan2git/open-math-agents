import Seven257Restricted
import Seven257Post31BothG0
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s3 : S := (452954,[13,37,191,6121,8191,15583],52)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h3 : ¬Seed257Restricted.possible {37,61} s3 := by
  apply Seed257Restricted.cut {37,61} 12 0x38a87ce1cf3ce003a623828e0a003aa02c0a8c00e238d8b93c3ca00e8ce00a88300ae08280 _ [] (by decide +kernel)
  simp

def s4 : S := (15392,[13,37,191,487,6121,8191],47)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h4 : ¬Seed257Restricted.possible {37,61} s4 := by
  apply Seed257Restricted.cut {37,61} 14 0x28e0a33ca03e82812e8c0a96a1e8ca002e88a020003e30e289c3883e0a20a03888930a20e8810 _ [s2,s3] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h2,h3⟩

def s5 : S := (6122,[13,37,191,487,6121],34)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h5 : ¬Seed257Restricted.possible {37,61} s5 := by
  apply Seed257Restricted.cut {37,61} 12 0x3b8829a2380e782ccc28003e282680e68980e2224a7e0a20a188c00 _ [s1,s4] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h1,h4⟩

end Seven257Post31Both
