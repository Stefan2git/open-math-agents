import Seven257Restricted
import Seven257Post31Only61G119
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s360 : S := (48992,[47,103,607,1531,8191,15583],55)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h360 : ¬Seed257Restricted.possible {37,61} s360 := by
  apply Seed257Restricted.cut {37,61} 13 0xe38e03ce332880e70298ce0e0e0f220a13e22282300a23382388328a222288280a00e22a20a02a201 _ [s358] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h358

def s361 : S := (15584,[47,103,487,607,1531,8191],50)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h361 : ¬Seed257Restricted.possible {37,61} s361 := by
  apply Seed257Restricted.cut {37,61} 15 0xe388a8a60a631a4a4e0288299a0e6280a0a2282003a80a80a83128888a8888280e880a88280a883281290 _ [s357] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h357

def s362 : S := (1048448,[487,607,1531,8191,13183,131071,524287,770047],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h362 : ¬Seed257Restricted.possible {37,61} s362 := by
  apply Seed257Restricted.cut {37,61} 15 0x399a0cb7828e32808ce3e038298a780e0e029e0e200b8c38cc72280e32802e10e34 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
