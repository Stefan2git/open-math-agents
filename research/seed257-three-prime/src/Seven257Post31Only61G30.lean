import Seven257Restricted
import Seven257Post31Only61G26
import Seven257Post31Only61G27
import Seven257Post31Only61G28
import Seven257Post31Only61G29
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s90 : S := (1048448,[751,1663,19423,131071,388111,499711,1048447],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h90 : ¬Seed257Restricted.possible {37,61} s90 := by
  apply Seed257Restricted.cut {37,61} 15 0x3e0a4a4e379ca0c298a1a4e1fa60e2038ce31c38ce1289398c80a728869e6980e34e32831c00c _ [] (by decide +kernel)
  simp

def s91 : S := (499712,[61,751,1663,8191,19423,131071,388111],85)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h91 : ¬Seed257Restricted.possible {37,61} s91 := by
  apply Seed257Restricted.cut {37,61} 18 0x28e82828c38288882a038c28ca00a88a002e08b2042a638d3889ca08d3380a80a883032e08a820a0a2080 _ [s79,s81,s85,s89] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h79,h81,h85,h89⟩

def s92 : S := (33292034,[127,1663,19423,131071,262111,573763,7995391],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h92 : ¬Seed257Restricted.possible {37,61} s92 := by
  apply Seed257Restricted.cut {37,61} 14 0x3e38c0e339a0a00a67723cc39a03c30ba303a0e0e31e3428983788983ce0f3798e0a0298a202880f1ca00 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
