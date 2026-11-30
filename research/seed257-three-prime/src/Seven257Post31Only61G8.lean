import Seven257Restricted
import Seven257Post31Only61G7
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s24 : S := (67108352,[13,127,19423,524287,1566847,1994623,6152191,67108351],130)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h24 : ¬Seed257Restricted.possible {37,61} s24 := by
  apply Seed257Restricted.cut {37,61} 14 0x29a4ca929828828689e70a4ce4e0a20389a6783938cfc3d38cc38a0a30a210e8988e0a300e9c2a20000 _ [] (by decide +kernel)
  simp

def s25 : S := (1048574,[13,127,751,12241,15583,19423,131071,524287],94)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h25 : ¬Seed257Restricted.possible {37,61} s25 := by
  apply Seed257Restricted.cut {37,61} 14 0x3da0fa429a4393c39ce1e280e90f30e33ac2c0b8000e3a280a804e32898a003a0e0e370a262800 _ [s23,s24] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h23,h24⟩

def s26 : S := (109051904,[13,127,19423,131071,391711,1994623,6152191],100)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h26 : ¬Seed257Restricted.possible {37,61} s26 := by
  apply Seed257Restricted.cut {37,61} 12 0x38dde0a0a4a26e80c8e0a0288d8e87838a038e88029e30aa004a69e83a0403cff42a000 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
