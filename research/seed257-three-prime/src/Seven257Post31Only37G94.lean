import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s282 : S := (30797678,[73,210943,524221,1048573,1572511,4194271,6267367,8126431],147)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h282 : ¬Seed257Restricted.possible {37,61} s282 := by
  apply Seed257Restricted.cut {37,61} 15 0x38f8c28ca0ce00ccf8d33e34cc0e4e2338789838d0a228669380e28380 _ [] (by decide +kernel)
  simp

def s283 : S := (507902,[73,49141,131071,210943,253951,262111,391711],107)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h283 : ¬Seed257Restricted.possible {37,61} s283 := by
  apply Seed257Restricted.cut {37,61} 21 0xa6287f80e3380e338381e3383838c7382884a673800a2884b2820a221a24e0e0ca220 _ [s282] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h282

def s284 : S := (210944,[31,73,8191,12241,49141,131071,210943],84)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h284 : ¬Seed257Restricted.possible {37,61} s284 := by
  apply Seed257Restricted.cut {37,61} 17 0xe3399e303cce6880e438ca18e31a48de029828a21ca1e4a0e0c0a223380a222330e220 _ [s283] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h283

end Seven257Post31Only37
