import Seven257Restricted
import Seven257Post31Only61G129
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s390 : S := (1048448,[103,4831,49141,131071,499711,524287,770047,1048447],125)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h390 : ¬Seed257Restricted.possible {37,61} s390 := by
  apply Seed257Restricted.cut {37,61} 16 0xf9e6379838ce4e0a20e0a20e3030e2263283873832801e3839a260e0e069938c8d0 _ [s389] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h389

def s391 : S := (770048,[103,4831,8191,49141,131071,499711,524287,770047],118)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h391 : ¬Seed257Restricted.possible {37,61} s391 := by
  apply Seed257Restricted.cut {37,61} 17 0x329e0a660f83ce4e61a228283884289298282807a6620e0a4a0a0a2129c0 _ [s388,s390] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h388,h390⟩

def s392 : S := (499712,[47,103,4831,8191,49141,131071,499711],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h392 : ¬Seed257Restricted.possible {37,61} s392 := by
  apply Seed257Restricted.cut {37,61} 19 0xb3363fe303280a6982892238ca00e22c1e48dc38a03880a220 _ [s391] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h391

end Seven257Post31Only61
