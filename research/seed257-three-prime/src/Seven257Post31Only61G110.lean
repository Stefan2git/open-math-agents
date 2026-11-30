import Seven257Restricted
import Seven257Post31Only61G108
import Seven257Post31Only61G109
/-! Adaptive trace for the post-31 residual Only61. -/
namespace Seven257Post31Only61
open CapacityFrontier (S)
def s330 : S := (6008,[61,103,607,3061,6007],42)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h330 : ¬Seed257Restricted.possible {37,61} s330 := by
  apply Seed257Restricted.cut {37,61} 16 0xea06d39e0e92983880289c8288883a20a138ca21f000e3788e1c28c28a0a0380a23820 _ [s329,s325,s328] (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨h329,h325,h328⟩

def s331 : S := (3995648,[103,1531,1951,6007,16381,131071,155383,1048573],105)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h331 : ¬Seed257Restricted.possible {37,61} s331 := by
  apply Seed257Restricted.cut {37,61} 13 0x39e2680a3289a42ca698289290e2863c3ca003ccb34e6728280e33690f280f29c28a03ca000a4 _ [] (by decide +kernel)
  simp

def s332 : S := (3135488,[103,1951,6007,16381,131071,155383,1048573,3135487],116)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h332 : ¬Seed257Restricted.possible {37,61} s332 := by
  apply Seed257Restricted.cut {37,61} 15 0x2db7988d0fa638c80e4a4a7038e320cca260e69839333882803888a20a2303888a20e230a304a68c0 _ [] (by decide +kernel)
  simp

end Seven257Post31Only61
