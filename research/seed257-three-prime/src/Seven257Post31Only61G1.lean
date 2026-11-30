import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s3 : S := (3405824,[127,751,1213,1663,24481,131071,499423,524287,1048447],123)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h3 : ¬Seed257Restricted.possible {37,61} s3 := by
  apply Seed257Restricted.cut {37,61} 15 0x3a683389ce280290e8264a4e83728280b263a4e34a4289838cc380e233380f838838838cc0a338a00 _ [] (by decide +kernel)
  simp

def s4 : S := (63926144,[127,1213,1663,24481,131071,524287,2096893,6152191,63926143],144)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h4 : ¬Seed257Restricted.possible {37,61} s4 := by
  apply Seed257Restricted.cut {37,61} 14 0x2cb1ca6a10cffb6938003ce24f3a70a30393e3384a4e03f838c38e300a24a82870a628040a692828a04 _ [] (by decide +kernel)
  simp

def s5 : S := (49217528,[127,1213,1663,24481,131071,499423,524287,2096893,6152191],137)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h5 : ¬Seed257Restricted.possible {37,61} s5 := by
  apply Seed257Restricted.cut {37,61} 12 0xff8038a31f8c388f83838c00e282842988e0ce0ce698b029cce28286900e738428de4a70e281a40 _ [s4] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h4

end Seven257Post31Only61
