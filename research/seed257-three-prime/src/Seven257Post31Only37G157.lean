import Seven257Restricted
import Seven257Post31Only37G150
import Seven257Post31Only37G154
import Seven257Post31Only37G155
import Seven257Post31Only37G156
/-! Adaptive trace for the post-31 residual Only37. -/
namespace Seven257Post31Only37
open CapacityFrontier (S)
def s471 : S := (1048574,[3,73,383,823,3967,131071,1048447,1048573],91)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h471 : ¬Seed257Restricted.possible {37,61} s471 := by
  apply Seed257Restricted.cut {37,61} 14 0x38a1a62860a328cc288a622220a6284039a4a0a21cae0a682880398f8630a4a680000 _ [s464,s463,s467,s470] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h464,h463,h467,h470⟩

def s472 : S := (1048448,[3,73,383,823,3967,8191,131071,524287],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h472 : ¬Seed257Restricted.possible {37,61} s472 := by
  apply Seed257Restricted.cut {37,61} 12 0x398e279a4a23c003ea0a003fa82800aa88000a663898a28702a02a0a02ec0a80aa02a000 _ [s450,s452] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h450,h452⟩

def s473 : S := (1568768,[73,823,3967,8191,131071,524287,786431,1568767],113)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h473 : ¬Seed257Restricted.possible {37,61} s473 := by
  apply Seed257Restricted.cut {37,61} 14 0x38a633ca00b8d38a34e2838a000a6338da70e0e30a228c4ce039cce38783382897380e42889cd0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only37
