import Seven257Restricted
import Seven257Post31BothG27
import Seven257Post31BothG30
/-! Adaptive trace for the post-31 residual Both. -/
namespace Seven257Post31Both
open CapacityFrontier (S)
def s93 : S := (196584,[13,15607,75181,98047,131071,196583],81)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h93 : ¬Seed257Restricted.possible {37,61} s93 := by
  apply Seed257Restricted.cut {37,61} 14 0xf8a602a2218b28cc0a4b838793880e34e8ca139298a0a080e272810 _ [s92] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact h92

def s94 : S := (75182,[3,13,383,8191,15607,75181],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h94 : ¬Seed257Restricted.possible {37,61} s94 := by
  apply Seed257Restricted.cut {37,61} 19 0x2a220a1a24e223288a20282ca0288e028980283e20b0800e78c8a20a2230c0f888a0ca2232888c302a00 _ [s81,s83,s90,s93] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h81,h83,h90,h93⟩

def s95 : S := (131072,[13,8191,15607,36767,37591,131071],74)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h95 : ¬Seed257Restricted.possible {37,61} s95 := by
  apply Seed257Restricted.cut {37,61} 15 0x2a08e337828c1a268a0a48289f393d80fa0880f8339a260a4a8238ca1e0b300f8a0280e0300 _ [] (by decide +kernel)
  simp

end Seven257Post31Both
