import Seven257Restricted
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s120 : S := (776222,[3967,7591,16381,49141,131071,388111,524287],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h120 : ¬Seed257Restricted.possible {37,61} s120 := by
  apply Seed257Restricted.cut {37,61} 13 0x289a60f8a4fe0e4a43029e370e24e60cc3988ca0c0fc288c38ca068938338288880 _ [] (by decide +kernel)
  simp

def s121 : S := (242912,[127,191,3967,7591,16381,49141,131071],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h121 : ¬Seed257Restricted.possible {37,61} s121 := by
  apply Seed257Restricted.cut {37,61} 15 0xa7e70a30e0a03a770a2728779280288a0a029cce70e0e7338383980a234a22240a70a20 _ [s120] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h120

def s122 : S := (126944,[127,191,3967,7591,16381,49141],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h122 : ¬Seed257Restricted.possible {37,61} s122 := by
  apply Seed257Restricted.cut {37,61} 12 0xe328683e28803a7839ca2003cce338283803cca0e23382880c790a22220 _ [s121] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h121

end Seven257Post31Only37
