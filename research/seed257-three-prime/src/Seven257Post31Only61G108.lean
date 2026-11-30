import Seven257Restricted
import Seven257Post31Only61G102
import Seven257Post31Only61G103
import Seven257Post31Only61G107
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s324 : S := (131072,[61,103,6007,8191,19423,97927,131071],82)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h324 : ¬Seed257Restricted.possible {37,61} s324 := by
  apply Seed257Restricted.cut {37,61} 14 0x29f0f8e62860e3628988c0a328933828e01388e4ca0a21e7a0a1038ba000f698a20c833932890 _ [] (by decide +kernel)
  simp

def s325 : S := (19424,[61,103,6007,8191,12241,19423],62)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h325 : ¬Seed257Restricted.possible {37,61} s325 := by
  apply Seed257Restricted.cut {37,61} 15 0xa789ce0a0a22a01e223332988828280028c8a208a20a22028888c8a20a00e82388388c38838838cc800 _ [s308,s309,s322,s323,s324] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h308,h309,h322,h323,h324⟩

def s326 : S := (210944,[61,103,607,6007,12241,16381],58)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h326 : ¬Seed257Restricted.possible {37,61} s326 := by
  apply Seed257Restricted.cut {37,61} 14 0x29e0b8a0a2122883860a620e2629298a038c380a238386983882828ca080a23228828880 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
